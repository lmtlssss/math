/* Supply the native qbit.h and qbit.c. Test exact parity before and after
   a single-qubit phase gate. q_even returns twice the even probability. Its prefix counts
   Y axes, with X on the rest. Set this count to zero for Walsh parity. */
#include "qbit.h"
#include <stdio.h>
#include <stdlib.h>
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr,"failure at line %d\n",__LINE__); return 1; } } while(0)
int main(void) {
    unsigned sizes[]={2,3,5,8,16,32,128,1024,65536};
    puts("wires sign branch0 branch1 one_Y_even_x2 full_even_x2 after_Z_x2 restored_x2");
    for (unsigned s=0;s<sizeof sizes/sizeof sizes[0];s++) {
        unsigned n=sizes[s];
        for (unsigned b=0;b<2;b++) {
            REQUIRE(q_init(0,n,2*b)==Q_OK);
            for (unsigned i=0;i<n;i++) {
                REQUIRE(q_bit(0,i,0)==0 && q_bit(0,i,1)==1);
                if(i) REQUIRE(q_even(0,i)==1+((i%2)?0:((i%4==2)^b?-1:1)));
            }
            int p=q_even(0,0);
            REQUIRE(p==2*(1-(int)b));
            REQUIRE(q_gate(Q_Z,0,n/2)==Q_OK);
            int z=q_even(0,0);
            REQUIRE(z==2*(int)b);
            REQUIRE(q_gate(Q_Z,0,n/2)==Q_OK);
            REQUIRE(q_even(0,0)==p && q_phase()==(int)(2*b));
            printf("%u %u %d %d %d %d %d %d\n",n,b,q_bit(0,0,0),q_bit(0,0,1),
                   q_even(0,1),p,z,q_even(0,0));
        }
    }
    return 0;
}
