#include <stdio.h>
#include <stdlib.h>

static int A[27][27];
static void init_schlafli(void) {
    int type[27], p1[27], p2[27], idx = 0;
    for (int i = 1; i <= 6; i++) { type[idx]=0; p1[idx]=i; p2[idx]=0; idx++; }
    for (int i = 1; i <= 6; i++) { type[idx]=1; p1[idx]=i; p2[idx]=0; idx++; }
    for (int i = 1; i <= 6; i++)
        for (int j = i+1; j <= 6; j++) { type[idx]=2; p1[idx]=i; p2[idx]=j; idx++; }
    for (int i = 0; i < 27; i++)
        for (int j = 0; j < 27; j++) {
            if (i == j) { A[i][j] = 0; continue; }
            int ti = type[i], tj = type[j];
            if (ti == tj) A[i][j] = (ti == 2 && p1[i]!=p1[j] && p1[i]!=p2[j] && p2[i]!=p1[j] && p2[i]!=p2[j]) ? 1 : 0;
            else if ((ti==0 && tj==1) || (ti==1 && tj==0)) A[i][j] = (p1[i] != p1[j]) ? 1 : 0;
            else { int a = (ti==2)?j:i, c = (ti==2)?i:j; A[i][j] = (p1[a]==p1[c] || p1[a]==p2[c]) ? 1 : 0; }
        }
}

static inline int is_F45(int M[6][6]) {
    int deg[6] = {0};
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++) deg[i] += M[i][j];
    int c1=0, c2=0, c3=0, d1[2], d3[2];
    for (int i = 0; i < 6; i++) {
        if (deg[i] == 1) { if (c1 < 2) d1[c1] = i; c1++; }
        else if (deg[i] == 2) c2++;
        else if (deg[i] == 3) { if (c3 < 2) d3[c3] = i; c3++; }
        else return 0;
    }
    if (c1 != 2 || c2 != 2 || c3 != 2) return 0;
    if (!M[d3[0]][d3[1]]) return 0;
    if (M[d1[0]][d1[1]]) return 0;
    int a0 = M[d1[0]][d3[0]], a1 = M[d1[0]][d3[1]];
    int b0 = M[d1[1]][d3[0]], b1 = M[d1[1]][d3[1]];
    return (a0 + a1 == 1) && (b0 + b1 == 1) && (a0 != b0);
}

static void check_onesided(const char *label, int u, int v, int is_edge) {
    int max_hurt_any = 0, max_hurt_ey_canon = 0;
    for (int w = 0; w < 27; w++) {
        for (int exy = 0; exy < 4; exy++) {
            int ex = exy & 1, ey = (exy >> 1) & 1;
            int sum_hurt = 0;
            for (int p2 = 0; p2 < 27; p2++)
            for (int p3 = 0; p3 < 27; p3++)
            for (int p4 = 0; p4 < 27; p4++) {
                int pts[6] = {u, v, p2, p3, p4, w};
                int ip_i[15], ip_j[15], nip = 0;
                for (int i = 0; i < 6; i++)
                    for (int j = i+1; j < 6; j++)
                        if (pts[i] == pts[j]) { ip_i[nip] = i; ip_j[nip] = j; nip++; }
                int M[6][6] = {{0}};
                for (int i = 0; i < 6; i++)
                    for (int j = 0; j < 6; j++)
                        M[i][j] = (pts[i] != pts[j]) ? A[pts[i]][pts[j]] : 0;
                int worst_h = 0;
                for (int im = 0; im < (1 << nip); im++) {
                    for (int b = 0; b < nip; b++) M[ip_i[b]][ip_j[b]] = M[ip_j[b]][ip_i[b]] = (im >> b) & 1;
                    M[0][5] = M[5][0] = ex;
                    M[1][5] = M[5][1] = ey;
                    M[0][1] = M[1][0] = 0; int b0 = is_F45(M);
                    M[0][1] = M[1][0] = 1; int b1 = is_F45(M);
                    int cx = (w == u) ? ex : A[u][w];
                    int cy = (w == v) ? ey : A[v][w];
                    M[0][5] = M[5][0] = cx;
                    M[1][5] = M[5][1] = cy;
                    M[0][1] = M[1][0] = 0; int c0 = is_F45(M);
                    M[0][1] = M[1][0] = 1; int c1 = is_F45(M);
                    // For is_edge=1, we want Delta = f1-f0 > 0, so hurt = (c1-c0) - (b1-b0)
                    // For is_edge=0, we want Delta = f1-f0 < 0, so hurt = (b1-b0) - (c1-c0)
                    int h = is_edge ? ((c1 - c0) - (b1 - b0)) : ((b1 - b0) - (c1 - c0));
                    if (h > worst_h) worst_h = h;
                    if (worst_h == 2) break;
                }
                sum_hurt += worst_h;
            }
            if (sum_hurt > max_hurt_any) max_hurt_any = sum_hurt;
            if (ey == A[v][w] && sum_hurt > max_hurt_ey_canon) max_hurt_ey_canon = sum_hurt;
        }
    }
    printf("%s ONE-SIDED HURT (any H_i):\n", label);
    printf("  max hurt (any ex, ey):    %d / 19683 = %.6f\n", max_hurt_any, (double)max_hurt_any/19683.0);
    printf("  max hurt (ey=A[v,w] fix): %d / 19683 = %.6f !!\n", max_hurt_ey_canon, (double)max_hurt_ey_canon/19683.0);
}

static void check_k2(const char *label, int u, int v, int is_edge, int exp_x, int exp_xy) {
    int max_x = 0, max_xy = 0;
    for (int w1 = 0; w1 < 27; w1++)
    for (int w2 = 0; w2 < 27; w2++) {
        int sum_x = 0, sum_xy = 0;
        for (int p3 = 0; p3 < 27; p3++)
        for (int p4 = 0; p4 < 27; p4++) {
            int pts[6] = {u, v, p3, p4, w1, w2};
            int ip_i[15], ip_j[15], nip = 0;
            for (int i = 0; i < 6; i++)
                for (int j = i+1; j < 6; j++)
                    if (pts[i] == pts[j]) { ip_i[nip] = i; ip_j[nip] = j; nip++; }
            int M[6][6] = {{0}};
            for (int i = 0; i < 6; i++)
                for (int j = 0; j < 6; j++)
                    M[i][j] = (pts[i] != pts[j]) ? A[pts[i]][pts[j]] : 0;
            int best_x = 0, best_xy = 0;
            for (int im = 0; im < (1 << nip); im++) {
                for (int b = 0; b < nip; b++) M[ip_i[b]][ip_j[b]] = M[ip_j[b]][ip_i[b]] = (im >> b) & 1;
                int cx4 = (w1 == u) ? M[0][4] : A[u][w1];
                int cx5 = (w2 == u) ? M[0][5] : A[u][w2];
                int cy4 = (w1 == v) ? M[1][4] : A[v][w1];
                int cy5 = (w2 == v) ? M[1][5] : A[v][w2];
                M[0][4]=M[4][0]=cx4; M[0][5]=M[5][0]=cx5;
                M[1][4]=M[4][1]=cy4; M[1][5]=M[5][1]=cy5;
                M[0][1]=M[1][0]=0; int c0 = is_F45(M);
                M[0][1]=M[1][0]=1; int c1 = is_F45(M);
                int cd = c1 - c0;
                for (int m4 = 0; m4 < 16; m4++) {
                    int ex4 = m4 & 1, ex5 = (m4>>1)&1, ey4 = (m4>>2)&1, ey5 = (m4>>3)&1;
                    M[0][4]=M[4][0]=ex4; M[0][5]=M[5][0]=ex5;
                    M[1][4]=M[4][1]=ey4; M[1][5]=M[5][1]=ey5;
                    M[0][1]=M[1][0]=0; int b0 = is_F45(M);
                    M[0][1]=M[1][0]=1; int b1 = is_F45(M);
                    int h = is_edge ? (cd - (b1 - b0)) : ((b1 - b0) - cd);
                    if (h > best_xy) best_xy = h;
                    if (ey4 == cy4 && ey5 == cy5 && h > best_x) best_x = h;
                }
                if (best_x == 2 && best_xy == 2) break;
            }
            sum_x += best_x;
            sum_xy += best_xy;
        }
        if (sum_x > max_x) max_x = sum_x;
        if (sum_xy > max_xy) max_xy = sum_xy;
    }
    printf("%s k=2 MULTI-BAD HURT (any H_i): x-only=%d/729 (C2_x=6*%d/729), x+y=%d/729 (C2_xy=6*%d/729)\n",
           label, max_x, max_x, max_xy, max_xy);
    if (max_x != exp_x || max_xy != exp_xy) { fprintf(stderr, "MISMATCH!\n"); exit(1); }
}

int main(void) {
    init_schlafli();
    check_onesided("EDGE (0,7)", 0, 7, 1);
    check_onesided("NON-EDGE (0,1)", 0, 1, 0);
    check_k2("EDGE (0,7)", 0, 7, 1, 208, 342);
    check_k2("NON-EDGE (0,1)", 0, 1, 0, 128, 230);
    return 0;
}
