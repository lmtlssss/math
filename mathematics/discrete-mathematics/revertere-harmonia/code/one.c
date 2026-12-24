/* one.c: the figure of revertere harmonia, run out and back.
 *
 * three registers say 4, 29 and 67. the law takes 29 from 67, takes 33, takes 4, and leaves 1. the place goes down to 33
 * and comes up to 4, or stays where it is while 33 is made on a lent wire. either way the way back, which glean printed,
 * gives 4, 29 and 67 again. */
#include <stdio.h>
#include <string.h>
#include "one.inc"

static one w, was;
static uint64_t fold(uint64_t h) {
    for (size_t i = 0; i < sizeof w; i++) h = (h ^ ((const unsigned char *)&w)[i]) * 1099511628211u;
    return h;
}
int main(void) {
    int ok = 1;
    uint64_t h = 1469598103934665603u;
    memset(&w, 0, sizeof w);
    w.place[0] = 4; w.word[0] = 29; w.turned[0] = 67;
    was = w;
    figure(&w);
    const long long left = (long long)w.turned[0];
    ok &= w.place[0] == 4 && w.word[0] == 29 && w.turned[0] == 1;
    h = fold(h);
    figure_back(&w);
    ok &= !memcmp(&w, &was, sizeof w);
    figure_lent(&w);
    ok &= w.place[0] == 4 && w.word[0] == 29 && w.turned[0] == 1;
    h = fold(h);
    figure_lent_back(&w);
    ok &= !memcmp(&w, &was, sizeof w);
    printf("one: 67 less 29, less 33, less 4, is %lld, %016llx, %s\n", left, (unsigned long long)h, ok ? "returned" : "lost");
    return !ok;
}
