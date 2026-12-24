import Walk

/-! Vanishing of every square-summable limiting orbit. The gap argument
uses equality at a single coefficient, so it also covers two walkers. -/
noncomputable section
open Finset Filter Topology
namespace Thread
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Edge (x : ι → ℤ) (s : Finset ι) (a : ℤ) : Prop :=
  (∀ i, i ∈ s ↔ x i = a) ∧ ∀ i, a ≤ x i

structure Orbit (ι : Type) [Fintype ι] [DecidableEq ι] where
  z : ℤ → (ι → ℤ) → (ι → Bool) → ℂ
  w : ℤ → (ι → ℤ) → (ι → Bool) → ℂ
  step : ∀ t x c, z (t+1) (move x c) c = w t x c
  finite : ∀ t c, Summable fun x => ‖w t x c‖^2
  matchZero : ∀ t x, z t x = 0 ↔ w t x = 0
  rigid : ∀ t x (s : Finset ι) (a : ℤ), (∀ i, i ∈ s ↔ x i = a) → 2 ≤ s.card →
    (∀ c, ¬Aligned s c → z t x c = 0) → (∀ c, ¬Aligned s c → w t x c = 0) →
    (∀ c, z t x (flipSet s c) = -z t x c) ∧ (∀ c, w t x (flipSet s c) = -w t x c)
  lone : ∀ t x c i, (∀ j, j ≠ i → x i < x j) → (∃ j, c j = true) →
    z t x c = 0 ∧ w t x c = 0
  right : ∀ t x c i, (∀ j, j ≠ i → x j < x i) → c i = false → z t x c = 0

variable (u : Orbit ι)

omit [Fintype ι] [DecidableEq ι] in
theorem mixed {s : Finset ι} {c : ι → Bool} (h : ¬Aligned s c) :
    (∃ i ∈ s, c i = false) ∧ ∃ i ∈ s, c i = true := by
  unfold Aligned at h
  push Not at h
  obtain ⟨i,hi,j,hj,e⟩ := h
  cases ai : c i <;> cases aj : c j <;> simp_all only [ne_eq, not_true_eq_false]
  · exact ⟨⟨i,hi,ai⟩,⟨j,hj,aj⟩⟩
  · exact ⟨⟨j,hj,aj⟩,⟨i,hi,ai⟩⟩

theorem Orbit.one (_hk : 2 ≤ Fintype.card ι) (t : ℤ) (x : ι → ℤ) (i : ι)
    (hi : ∀ j, j ≠ i → x i < x j) : u.z t x = 0 := by
  have hz (c : ι → Bool) (hc : ∃ j, c j = true) := u.lone t x c i hi hc
  funext c
  change u.z t x c = 0
  by_cases hv : ∃ j, c j = true
  · exact (hz c hv).1
  have hc (j) : c j = false := Bool.eq_false_iff.mpr (fun a => hv ⟨j,a⟩)
  obtain ⟨b,_,hb⟩ := exists_max_image univ x ⟨i,mem_univ i⟩
  by_cases hu : ∀ j, j ≠ b → x j < x b
  · exact u.right t x c b hu (hc b)
  push Not at hu
  obtain ⟨j,hn,hj⟩ := hu
  let s := univ.filter (fun k => x k = x b)
  have hs (k) : k ∈ s ↔ x k = x b := by simp [s]
  have hb' := (hs b).mpr rfl
  have hj' := (hs j).mpr (le_antisymm (hb j (mem_univ j)) hj)
  have h₂ : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨j,hj',b,hb',hn⟩
  have mix (d) (hd : ¬Aligned s d) : u.z t x d = 0 ∧ u.w t x d = 0 := by
    obtain ⟨k,_,he⟩ := (mixed hd).2
    exact hz d ⟨k,he⟩
  have he := (u.rigid t x s (x b) hs h₂ (fun d hd => (mix d hd).1)
    (fun d hd => (mix d hd).2)).1 c
  have hf : flipSet s c b = true := by simp [flipSet,hb',hc]
  rw [(hz _ ⟨b,hf⟩).1] at he
  exact neg_eq_zero.mp he.symm

theorem Orbit.zero (hk : 2 ≤ Fintype.card ι) :
    ∀ (t : ℤ) (x : ι → ℤ), u.z t x = 0 := by
  have aux (m : ℕ) : ∀ (s : Finset ι), s.card = m → s.Nonempty →
      ∀ (t : ℤ) (x : ι → ℤ) (a : ℤ), Edge x s a → u.z t x = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm hs
      obtain ⟨i,hi⟩ := hs
      by_cases hm' : 2 ≤ s.card
      case neg =>
        intro t x a h
        apply u.one hk t x i
        intro j hn
        have hj : j ∉ s := fun hj => by
          have := Finset.one_lt_card.mpr ⟨j,hj,i,hi,hn⟩
          omega
        rw [(h.1 i).mp hi]
        exact lt_of_le_of_ne (h.2 j) (fun he => hj ((h.1 j).mpr he.symm))
      have smaller (d : Finset ι) (hd : d ⊂ s) (hn : d.Nonempty) :=
        ih d.card (hm ▸ card_lt_card hd) d rfl hn
      have mix (t : ℤ) (x : ι → ℤ) (a : ℤ) (h : Edge x s a) (c) (hc : ¬Aligned s c) :
          u.z t x c = 0 ∧ u.w t x c = 0 := by
        obtain ⟨⟨b,hb,cb⟩,j,hj,cj⟩ := mixed hc
        constructor
        · let d := s.filter fun k => c k = true
          have hd : d ⊂ s := ⟨filter_subset _ _,fun e => by simpa [d,cb] using e hb⟩
          have hg : Edge (back x c) d (a-1) := by
            constructor
            · intro k
              have := h.2 k
              cases ck : c k <;> simp [d,h.1,ck,back]; omega
            · intro k
              have := h.2 k
              unfold back
              split <;> omega
          have hz := (u.matchZero _ _).mp (smaller d hd ⟨j,mem_filter.mpr ⟨hj,cj⟩⟩ (t-1) _ _ hg)
          simpa [hz] using u.step (t-1) (back x c) c
        · let d := s.filter fun k => c k = false
          have hd : d ⊂ s := ⟨filter_subset _ _,fun e => by simpa [d,cj] using e hj⟩
          have hg : Edge (move x c) d a := by
            constructor
            · intro k
              have := h.2 k
              cases ck : c k <;> simp [d,h.1,ck,move]; omega
            · intro k
              have := h.2 k
              unfold move
              split <;> omega
          rw [← u.step, smaller d hd ⟨b,mem_filter.mpr ⟨hb,cb⟩⟩ (t+1) _ _ hg]
          rfl
      have anti (t x a) (h : Edge x s a) :=
        u.rigid t x s a h.1 hm' (fun c hc => (mix t x a h c hc).1)
          (fun c hc => (mix t x a h c hc).2)
      intro t x a he
      have vanish (c : ι → Bool) (hc : ∀ j ∈ s, c j = false) : u.w t x c = 0 := by
        let y (l : ℕ) (j : ι) := if j ∈ s then x j - (l : ℤ) else x j
        have hy (l : ℕ) : Edge (y l) s (a - (l : ℤ)) := by
          have ha (j : ι) : (j ∈ s ↔ y l j = a - (l : ℤ)) ∧ a - (l : ℤ) ≤ y l j := by
            have := he.2 j
            by_cases hj : j ∈ s
            · simp [y,hj,(he.1 j).mp hj]
            · have hx := mt (he.1 j).mpr hj
              simp [y,hj]; omega
          exact ⟨fun j => (ha j).1, fun j => (ha j).2⟩
        have hy' (l : ℕ) : Edge (move (y l) c) s (a - (l : ℤ)) := by
          have ha (j : ι) : (j ∈ s ↔ move (y l) c j = a - (l : ℤ)) ∧
              a - (l : ℤ) ≤ move (y l) c j := by
            have := (hy l).2 j
            have hj := (hy l).1 j
            by_cases hjs : j ∈ s
            · simp [move,hjs,hc j hjs,(hj.mp hjs)]
            · have hx := mt hj.mpr hjs
              cases e : c j <;> simp [move,hjs,e] <;> omega
          exact ⟨fun j => (ha j).1, fun j => (ha j).2⟩
        have step' (l : ℕ) : move (y (l+1)) (flipSet s c) = move (y l) c := by
          funext j
          by_cases hj : j ∈ s
          · simp [move,y,hj,flipSet,hc j hj]; omega
          · simp [move,y,hj,flipSet]
        have eq (l : ℕ) : u.w t (y l) c = u.w t x c := by
          induction l with
          | zero => simp [show y 0 = x by ext j; simp [y]]
          | succ l ih' =>
            have h := (anti t _ _ (hy (l+1))).2 c
            rw [← u.step, step', (anti (t+1) _ _ (hy' l)).1, u.step] at h
            exact (neg_inj.mp h).symm.trans ih'
        have inj : Function.Injective y := by
          intro l r hh
          have := congrFun hh i
          simp [y,hi] at this
          omega
        have hsum := (u.finite t c).comp_injective inj
        have hlim : Tendsto (fun _ : ℕ => ‖u.w t x c‖ ^ 2) atTop (𝓝 0) := by
          simpa only [Function.comp_def,eq] using hsum.tendsto_atTop_zero
        simpa using tendsto_nhds_unique tendsto_const_nhds hlim
      apply (u.matchZero t x).mpr
      funext c
      change u.w t x c = 0
      by_cases h : Aligned s c
      · cases ci : c i
        · exact vanish c (fun j hj => (h j hj i hi).trans ci)
        · have hh := (anti t x a he).2 c
          rw [vanish _ (fun j hj => by simp [flipSet,hj,h j hj i hi,ci])] at hh
          exact neg_eq_zero.mp hh.symm
      · exact (mix t x a he c h).2
  intro t x
  have hn : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,hi⟩ := exists_min_image univ x univ_nonempty
  let s := univ.filter fun j => x j = x i
  exact aux s.card s rfl ⟨i,by simp [s]⟩ t x (x i)
    ⟨fun j => by simp [s],fun j => hi j (mem_univ j)⟩
end Thread
