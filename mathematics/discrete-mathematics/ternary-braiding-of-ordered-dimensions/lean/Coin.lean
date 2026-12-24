import Walk
import Walsh
import Phase

/-! Coin at any finite set of occupied sites. Labels may have arbitrary finite type.
The proofs work in the full coin space, including all spectator directions. -/

noncomputable section
open scoped ComplexConjugate
namespace Thread

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def sites (x : ι → α) : Finset (Finset ι) :=
  Finset.univ.image (fun i => Finset.univ.filter (fun j => x j = x i))

def weight (s : Finset ι) (w : ι → Bool) : ℕ :=
  (s.filter (fun i => w i = true)).card

def coinPhase (n q : ℕ) (x : ι → α) (w : ι → Bool) : ℂ :=
  ∏ s ∈ sites x, phase n q s.card (weight s w)

def coin (n q : ℕ) (x : ι → α) : ((ι → Bool) → ℂ) → (ι → Bool) → ℂ :=
  walshGate (coinPhase n q x)

theorem coinPhase_pairs (n q : ℕ) (x : ι → α) (w : ι → Bool) :
    coinPhase n q x w =
      ∏ s ∈ sites x, ∏ t ∈ s.powersetCard 2, phase n q 2 (weight t w) := by
  unfold coinPhase weight
  simp_rw [phase_pairs]

theorem coinPhase_norm (n q : ℕ) (x : ι → α) (w : ι → Bool) :
    ‖coinPhase n q x w‖ = 1 := by
  simp [coinPhase, norm_prod, phase_norm]

theorem coin_spec (n q : ℕ) (x : ι → α) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (coin n q x f) w = coinPhase n q x w * walsh f w :=
  walshGate_spec _ _ _

theorem coin_inverse (n q : ℕ) (x : ι → α) (f : (ι → Bool) → ℂ) :
    walshGate (fun w => conj (coinPhase n q x w)) (coin n q x f) = f :=
  walshGate_inverse _ _ (coinPhase_norm n q x)

theorem coin_injective (n q : ℕ) (x : ι → α) : Function.Injective (coin n q x) :=
  Function.LeftInverse.injective (coin_inverse n q x)

theorem coin_norm (n q : ℕ) (x : ι → α) (f : (ι → Bool) → ℂ) :
    ∑ c, ‖coin n q x f c‖ ^ 2 = ∑ c, ‖f c‖ ^ 2 :=
  walshGate_norm _ _ (coinPhase_norm n q x)

theorem coin_congr (n q : ℕ) {x : ι → α} {y : ι → β}
    (h : ∀ i j, x i = x j ↔ y i = y j) : coin n q x = coin n q y := by
  have he : sites x = sites y := by simp [sites, h]
  apply congrArg walshGate
  funext w
  simp only [coinPhase, he]

@[simp] theorem coin_zero (n q : ℕ) (x : ι → α) : coin n q x 0 = 0 := by
  apply walsh_injective
  funext w
  simp [coin_spec]

theorem coin_add (n q : ℕ) (x : ι → α) (f g : (ι → Bool) → ℂ) :
    coin n q x (f + g) = coin n q x f + coin n q x g := by
  apply walsh_injective
  funext w
  simp only [walsh_add, Pi.add_apply, coin_spec, mul_add]

theorem coin_smul (n q : ℕ) (x : ι → α) (z : ℂ) (f : (ι → Bool) → ℂ) :
    coin n q x (z • f) = z • coin n q x f := by
  apply walsh_injective
  funext w
  change walsh (coin n q x (fun c => z * f c)) w = walsh (fun c => z * coin n q x f c) w
  simp only [coin_spec, walsh_mul]
  ring

theorem coin_continuous (n q : ℕ) (x : ι → α) : Continuous (coin n q x) := by
  unfold coin walshGate walsh rawWalsh
  fun_prop

theorem mem_sites {x : ι → α} {s : Finset ι} {a : α}
    (hs : ∀ i, i ∈ s ↔ x i = a) (hp : s.Nonempty) : s ∈ sites x := by
  obtain ⟨i, hi⟩ := hp
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  ext j
  simp [hs j, (hs i).mp hi]

theorem sites_disjoint {x : ι → α} {s t : Finset ι}
    (hs : s ∈ sites x) (ht : t ∈ sites x) (hne : t ≠ s) :
    ∀ i ∈ t, i ∉ s := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  intro k hk hl
  have he : x j = x i := (Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hl).2
  apply hne
  simp only [he]

theorem site_factor (n q : ℕ) {x : ι → α} {s : Finset ι}
    (hs : s ∈ sites x) (w : ι → Bool) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ v : ι → Bool, (∀ i, i ∉ s → v i = w i) →
       coinPhase n q x v = phase n q s.card (weight s v) * u := by
  refine ⟨∏ t ∈ (sites x).erase s, phase n q t.card (weight t w), ?_, ?_⟩
  · simp [norm_prod, phase_norm]
  intro v hv
  unfold coinPhase
  rw [← Finset.mul_prod_erase _ _ hs]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  have h := sites_disjoint hs (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
  have he : t.filter (fun i => v i = true) = t.filter (fun i => w i = true) := by
    ext i
    by_cases hi : i ∈ t
    · simp [hv i (h i hi)]
    · simp [hi]
  simp [weight, he]

omit [Fintype ι] [DecidableEq ι] in
theorem weight_le (s : Finset ι) (w : ι → Bool) : weight s w ≤ s.card :=
  Finset.card_filter_le _ _

omit [Fintype ι] in
theorem weight_exists {s : Finset ι} (w : ι → Bool) {k : ℕ} (hk : k ≤ s.card) :
    ∃ v : ι → Bool, (∀ i, i ∉ s → v i = w i) ∧ weight s v = k := by
  obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq hk
  let v := fun i => if i ∈ s then decide (i ∈ t) else w i
  refine ⟨v, fun i hi => by simp [v, hi], ?_⟩
  have h : s.filter (fun i => v i = true) = t := by
    ext i
    by_cases hi : i ∈ s
    · simp [v, hi]
    · simp [hi, mt (@ht i) hi]
  simp [weight, h, he]

omit [Fintype ι] [DecidableEq ι] in
theorem signs_on_const (s : Finset ι) (w : ι → Bool) (b : Bool) :
    ∏ i ∈ s, signBit (w i) b = (if b then (-1 : ℂ) ^ weight s w else 1) := by
  cases b
  · simp [signBit]
  · have h (i : ι) : signBit (w i) true = if w i = true then -1 else 1 := by
      cases hw : w i <;> simp [signBit]
    simp only [h, weight, ← Finset.prod_filter, Finset.prod_const, ↓reduceIte]

theorem walshChar_eq_aligned {s : Finset ι} {w v c : ι → Bool}
    (ha : Aligned s c) (hv : ∀ i, i ∉ s → v i = w i)
    (hp : (-1 : ℂ) ^ weight s v = (-1 : ℂ) ^ weight s w) :
    walshChar v c = walshChar w c := by
  unfold walshChar
  rw [← Finset.prod_mul_prod_compl s, ← Finset.prod_mul_prod_compl s (fun i => signBit (w i) (c i))]
  congr 1
  · rcases s.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h]
    have h (u : ι → Bool) :
        ∏ j ∈ s, signBit (u j) (c j) = ∏ j ∈ s, signBit (u j) (c i) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [ha j hj i hi]
    rw [h v, h w, signs_on_const, signs_on_const, hp]
  · exact Finset.prod_congr rfl (fun i hi => by rw [hv i (Finset.mem_compl.mp hi)])

theorem walsh_eq_aligned {s : Finset ι} {f : (ι → Bool) → ℂ} {w v : ι → Bool}
    (ha : ∀ c, ¬Aligned s c → f c = 0) (hv : ∀ i, i ∉ s → v i = w i)
    (hp : (-1 : ℂ) ^ weight s v = (-1 : ℂ) ^ weight s w) :
    walsh f v = walsh f w := by
  unfold walsh rawWalsh
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : Aligned s c
  · rw [walshChar_eq_aligned hc hv hp]
  · rw [ha c hc, mul_zero, mul_zero]

theorem walshChar_flipSet (s : Finset ι) (w c : ι → Bool) :
    walshChar w (flipSet s c) = (-1 : ℂ) ^ weight s w * walshChar w c := by
  have he (i : ι) : signBit (w i) (flipSet s c i) =
      (if i ∈ s then signBit (w i) true else 1) * signBit (w i) (c i) := by
    by_cases hi : i ∈ s <;> cases hw : w i <;> cases hc : c i <;> simp [flipSet, hi, hc, signBit]
  unfold walshChar
  simp only [he, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  rw [hf, signs_on_const]
  simp

theorem walsh_flipSet (s : Finset ι) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    walsh (fun c => f (flipSet s c)) w = (-1 : ℂ) ^ weight s w * walsh f w := by
  have hi : Function.Involutive (flipSet s) := by
    intro c
    funext i
    by_cases h : i ∈ s <;> simp [flipSet, h]
  unfold walsh rawWalsh
  rw [mul_left_comm _ (walshScale ι), Finset.mul_sum _ _ ((-1 : ℂ) ^ weight s w)]
  congr 1
  apply Fintype.sum_equiv hi.toPerm
  intro c
  change walshChar w c * f (flipSet s c) =
      (-1 : ℂ) ^ weight s w * (walshChar w (flipSet s c) * f (flipSet s c))
  rw [walshChar_flipSet, ← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

theorem walsh_vanish {n q : ℕ} {x : ι → α} {s : Finset ι} {f : (ι → Bool) → ℂ}
    (hs : s ∈ sites x) (hi : ∀ c, ¬Aligned s c → f c = 0)
    (ho : ∀ c, ¬Aligned s c → coin n q x f c = 0)
    {a b : ℕ} (ha : a ≤ s.card) (hb : b ≤ s.card)
    (hp : phase n q s.card a ≠ phase n q s.card b)
    (w : ι → Bool) (he : (-1 : ℂ) ^ weight s w = (-1 : ℂ) ^ a)
    (he' : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b) : walsh f w = 0 := by
  obtain ⟨u, hu, h⟩ := site_factor n q hs w
  obtain ⟨v, hv, hva⟩ := weight_exists w ha
  obtain ⟨r, hr, hrb⟩ := weight_exists w hb
  have hvp : (-1 : ℂ) ^ weight s v = (-1 : ℂ) ^ weight s w := by rw [hva, he]
  have hrp : (-1 : ℂ) ^ weight s r = (-1 : ℂ) ^ weight s w := by rw [hrb, he, he']
  have heq := (walsh_eq_aligned ho hv hvp).trans (walsh_eq_aligned ho hr hrp).symm
  rw [coin_spec, coin_spec, walsh_eq_aligned hi hv hvp, walsh_eq_aligned hi hr hrp,
      h v hv, h r hr, hva, hrb] at heq
  by_contra hw
  exact hp (mul_right_cancel₀ (norm_ne_zero_iff.mp (show ‖u‖ ≠ 0 by rw [hu]; norm_num))
      (mul_right_cancel₀ hw heq))

theorem odd_only {s : Finset ι} {f : (ι → Bool) → ℂ}
    (hi : ∀ w, Even (weight s w) → walsh f w = 0) :
    ∀ c, f (flipSet s c) = -f c := by
  have h : (fun c => f (flipSet s c)) = (fun c => (-1 : ℂ) * f c) := by
    apply walsh_injective
    funext w
    rw [walsh_flipSet, walsh_mul]
    rcases Nat.even_or_odd (weight s w) with he | ho
    · simp [hi w he]
    · rw [ho.neg_one_pow]
  intro c
  simpa using congrFun h c

theorem coin_rigid {n q : ℕ} {x : ι → α} {s : Finset ι} {a : α} {f : (ι → Bool) → ℂ}
    (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2) (hs : ∀ i, i ∈ s ↔ x i = a)
    (hm : 2 ≤ s.card) (hl : s.card < n)
    (hi : ∀ c, ¬Aligned s c → f c = 0) (ho : ∀ c, ¬Aligned s c → coin n q x f c = 0) :
    (∀ c, f (flipSet s c) = -f c) ∧
    (∀ c, coin n q x f (flipSet s c) = -coin n q x f c) ∧
    (3 ≤ s.card → f = 0) := by
  have h := mem_sites hs (Finset.card_pos.mp (by omega))
  have he (w) (hw : Even (weight s w)) : walsh f w = 0 :=
    walsh_vanish h hi ho (Nat.zero_le _) hm (phase_even_ne n q s.card hn hq hm hl)
      w (by rw [hw.neg_one_pow, pow_zero]) (by norm_num)
  refine ⟨odd_only he, odd_only ?_, ?_⟩
  · intro w hw
    rw [coin_spec, he w hw, mul_zero]
  · intro hm'
    apply walsh_injective
    funext w
    rw [walsh_zero, Pi.zero_apply]
    rcases Nat.even_or_odd (weight s w) with hw | hw
    · exact he w hw
    · exact walsh_vanish h hi ho (by omega) hm' (phase_odd_ne n q s.card hn hq hm hl)
        w (by rw [hw.neg_one_pow, pow_one]) (by norm_num)

theorem coinPhase_full {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (q : ℕ) (w : ι → Bool) :
    coinPhase n q (fun _ : ι => a) w = phase n q n (weight Finset.univ w) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs : sites (fun _ : ι => a) = {Finset.univ} := by
    ext s
    simp [sites, eq_comm]
  simp [coinPhase, hs, hcard]

theorem coin_plus {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (f : (ι → Bool) → ℂ) (_hi : ∀ c, ¬Aligned Finset.univ c → f c = 0)
    (he : ∀ c, f (flipSet Finset.univ c) = f c) :
    coin n 1 (fun _ : ι => a) f = f := by
  apply walsh_injective
  funext w
  rw [coin_spec, coinPhase_full hn hcard]
  rcases Nat.even_or_odd (weight Finset.univ w) with hw | hw
  · rw [phase_even n 1 _ hn hw, one_mul]
  · have hz := walsh_flipSet Finset.univ f w
    rw [show (fun c => f (flipSet Finset.univ c)) = f from funext he, hw.neg_one_pow] at hz
    have hzero : walsh f w = 0 := by linear_combination (norm := ring) (1/2 : ℂ) * hz
    rw [hzero, mul_zero]

theorem coin_full {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (f : (ι → Bool) → ℂ) (c : ι → Bool) :
    coin n 2 (fun _ : ι => a) f c =
      (1 - Complex.I) / 2 * f c + (1 + Complex.I) / 2 * f (flipSet Finset.univ c) := by
  let A := (1 - Complex.I) / 2
  let B := (1 + Complex.I) / 2
  have h : coin n 2 (fun _ : ι => a) f =
      (fun c => A * f c) + (fun c => B * f (flipSet Finset.univ c)) := by
    apply walsh_injective
    funext w
    rw [coin_spec, coinPhase_full hn hcard, walsh_add, Pi.add_apply, walsh_mul,
        walsh_mul B (fun c => f (flipSet Finset.univ c))]
    simp only [walsh_flipSet]
    unfold A B
    rcases Nat.even_or_odd (weight Finset.univ w) with hw | hw
    · rw [phase_even n 2 _ hn hw, hw.neg_one_pow]
      ring
    · rw [phase_odd n _ hn hw, hw.neg_one_pow]
      ring
  exact congrFun h c

theorem coinPhase_singleton (n q : ℕ) {x : ι → α} {i : ι} (h : ∀ j, x j = x i → j = i)
    (w : ι → Bool) : coinPhase n q x (flipSet {i} w) = coinPhase n q x w := by
  have hs : ∀ j, j ∈ ({i} : Finset ι) ↔ x j = x i := by
    intro j
    rw [Finset.mem_singleton]
    exact ⟨fun he => congrArg x he, h j⟩
  obtain ⟨u, _, hu⟩ := site_factor n q (mem_sites hs (Finset.singleton_nonempty _)) w
  have he : ∀ j, j ∉ ({i} : Finset ι) → flipSet {i} w j = w j := by
    intro j hj
    simp only [flipSet, ite_eq_right hj]
  have hw (v : ι → Bool) : weight {i} v ≤ 1 := by simpa using weight_le {i} v
  rw [hu _ he, hu _ (fun _ _ => rfl), Finset.card_singleton, phase_one n q _ (hw _),
    phase_one n q _ (hw _)]

theorem walsh_mask (i : ι) (b : Bool) (f : (ι → Bool) → ℂ) (w : ι → Bool) :
    2 * walsh (fun c => if c i = b then f c else 0) w =
      walsh f w + signBit true b * walsh f (flipSet {i} w) := by
  have hk (c : ι → Bool) : walshChar (flipSet {i} w) c = signBit true (c i) * walshChar w c := by
    rw [walshChar_comm, walshChar_flipSet, walshChar_comm c w]
    cases h : c i <;> simp [weight, Finset.filter_singleton, h, signBit]
  unfold walsh rawWalsh
  rw [mul_left_comm, mul_left_comm (signBit true b), ← mul_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [hk]
  cases b <;> cases h : c i <;> simp [h, signBit] <;> ring

theorem coin_mask (n q : ℕ) {x : ι → α} {i : ι} (h : ∀ j, x j = x i → j = i)
    (b : Bool) (f : (ι → Bool) → ℂ) :
    coin n q x (fun c => if c i = b then f c else 0) =
      fun c => if c i = b then coin n q x f c else 0 := by
  apply walsh_injective
  funext w
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [coin_spec, mul_left_comm, walsh_mask, walsh_mask, coin_spec, coin_spec,
    coinPhase_singleton n q h]
  ring

theorem coin_singleton (n q : ℕ) {x : ι → α} {i : ι} (h : ∀ j, x j = x i → j = i)
    (b : Bool) (f : (ι → Bool) → ℂ) :
    ∑ c, (if c i = b then ‖coin n q x f c‖ ^ 2 else 0) =
      ∑ c, (if c i = b then ‖f c‖ ^ 2 else 0) := by
  have he := coin_norm n q x (fun c => if c i = b then f c else 0)
  rw [coin_mask n q h] at he
  simpa [apply_ite, ite_pow] using he


/-! Converse statements for the complete aligned-sector table. -/

theorem walshGate_mask {d : (ι → Bool) → ℂ} {i : ι}
    (h : ∀ w, d (flipSet {i} w) = d w) (b : Bool) (f : (ι → Bool) → ℂ) :
    walshGate d (fun c => if c i = b then f c else 0) =
      fun c => if c i = b then walshGate d f c else 0 := by
  apply walsh_injective
  funext w
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  rw [walshGate_spec, mul_left_comm, walsh_mask, walsh_mask, walshGate_spec, walshGate_spec, h]
  ring

theorem walshGate_preserves {s : Finset ι} {d : (ι → Bool) → ℂ} {f : (ι → Bool) → ℂ}
    (h : ∀ i ∈ s, ∀ w, d (flipSet {i} w) = d w)
    (hi : ∀ c, ¬Aligned s c → f c = 0) : ∀ c, ¬Aligned s c → walshGate d f c = 0 := by
  intro c hc
  unfold Aligned at hc
  push Not at hc
  obtain ⟨i,hi',j,hj,hne⟩ := hc
  have hh : (fun v => if v i = c i then if v j = c j then f v else 0 else 0) = 0 := by
    funext v
    by_cases hv : v i = c i
    · by_cases hw : v j = c j
      · have hr : ¬Aligned s v := fun ha => hne (hv.symm.trans ((ha i hi' j hj).trans hw))
        simp [hi v hr]
      · simp [hw]
    · simp [hv]
  have hr := congrArg (walshGate d) hh
  rw [walshGate_mask (h i hi') (c i) (fun v => if v j = c j then f v else 0),
      walshGate_mask (h j hj) (c j) f] at hr
  have hz : walshGate d 0 = 0 := by
    apply walsh_injective
    funext w
    simp [walshGate_spec]
  rw [hz] at hr
  simpa using congrFun hr c

theorem coin_spectator {n q : ℕ} {x : ι → α} {s : Finset ι} {f : (ι → Bool) → ℂ}
    (hs : s ∈ sites x) (hi : ∀ c, ¬Aligned s c → f c = 0)
    (u : ℂ) (hsupp : ∀ w, walsh f w ≠ 0 → phase n q s.card (weight s w) = u) :
    ∀ c, ¬Aligned s c → coin n q x f c = 0 := by
  let d := fun w : ι → Bool => u * ∏ t ∈ (sites x).erase s, phase n q t.card (weight t w)
  have he : coin n q x f = walshGate d f := by
    apply walsh_injective
    funext w
    rw [coin_spec, walshGate_spec]
    by_cases hw : walsh f w = 0
    · simp [hw]
    unfold coinPhase d
    rw [← Finset.mul_prod_erase _ _ hs, hsupp w hw]
  rw [he]
  refine walshGate_preserves ?_ hi
  intro i hi' w
  unfold d
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  have hd := sites_disjoint hs (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1
  have hw : weight t (flipSet {i} w) = weight t w := by
    unfold weight
    congr 1
    ext j
    by_cases hj : j ∈ t
    · have hne : j ≠ i := by
        intro hj'
        exact hd j hj (hj'.symm ▸ hi')
      simp [flipSet, hne]
    · simp [hj]
  rw [hw]

theorem coin_pair_iff {n q : ℕ} {x : ι → α} {s : Finset ι} {a : α} {f : (ι → Bool) → ℂ}
    (hn : 3 ≤ n) (hq : q = 1 ∨ q = 2) (hs : ∀ i, i ∈ s ↔ x i = a)
    (hm : s.card = 2) (hi : ∀ c, ¬Aligned s c → f c = 0) :
    (∀ c, ¬Aligned s c → coin n q x f c = 0) ↔ (∀ c, f (flipSet s c) = -f c) := by
  constructor
  · intro ho
    exact (coin_rigid hn hq hs (by omega) (by omega) hi ho).1
  intro he
  refine coin_spectator (mem_sites hs (Finset.card_pos.mp (by omega))) hi (phase n q 2 1) ?_
  intro w hw
  have h := walsh_flipSet s f w
  have hf : (fun c => f (flipSet s c)) = fun c => (-1 : ℂ) * f c := by
    funext c
    simp [he]
  rw [hf, walsh_mul] at h
  have hp := mul_right_cancel₀ hw h
  have hw' := weight_le s w
  rw [hm] at hw' ⊢
  have h1 : weight s w = 1 := by
    by_contra hw1
    have hl : weight s w = 0 ∨ weight s w = 2 := by omega
    rcases hl with hl | hl <;> rw [hl] at hp <;> norm_num at hp
  rw [h1]

theorem coin_plus_iff {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (f : (ι → Bool) → ℂ) (hi : ∀ c, ¬Aligned Finset.univ c → f c = 0) :
    (∀ c, ¬Aligned Finset.univ c → coin n 1 (fun _ : ι => a) f c = 0) ↔
      (∀ c, f (flipSet Finset.univ c) = f c) := by
  constructor
  · intro ho
    have hm : (Finset.univ : Finset ι).card = n := by simpa using hcard
    have hs : (Finset.univ : Finset ι) ∈ sites (fun _ : ι => a) :=
      mem_sites (a := a) (fun _ => by simp) (Finset.card_pos.mp (by omega))
    have hp : phase n 1 (Finset.univ : Finset ι).card 1 ≠
        phase n 1 (Finset.univ : Finset ι).card 3 := by rw [hm]; exact phase_odd_ne_full _ hn
    have he : (fun c => f (flipSet Finset.univ c)) = f := by
      apply walsh_injective
      funext w
      rw [walsh_flipSet]
      rcases Nat.even_or_odd (weight Finset.univ w) with hw | hw
      · rw [hw.neg_one_pow, one_mul]
      · have hz := walsh_vanish hs hi ho (by omega) (by omega) hp w
          (by rw [hw.neg_one_pow, pow_one]) (by norm_num)
        rw [hz, mul_zero]
    exact congrFun he
  · intro he
    rw [coin_plus hn hcard a f hi he]
    exact hi

theorem coin_full_aligned {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card ι = n)
    (a : α) (f : (ι → Bool) → ℂ) (hi : ∀ c, ¬Aligned Finset.univ c → f c = 0) :
    ∀ c, ¬Aligned Finset.univ c → coin n 2 (fun _ : ι => a) f c = 0 := by
  intro c hc
  have hf : ¬Aligned Finset.univ (flipSet Finset.univ c) := by
    intro he
    apply hc
    intro i h j h'
    simpa [flipSet] using he i h j h'
  rw [coin_full hn hcard, hi c hc, hi _ hf]
  ring
end Thread
