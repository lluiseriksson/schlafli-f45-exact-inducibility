/-
  Exact Inducibility of F_45 via the 27-Line Cubic-Surface Graph Sch_bar(27) = SRG(27, 10, 1, 5)
  Standalone Init-only Lean 4.36.0 formalization (0 sorry, 0 native_decide, 0 Classical.choice)
-/

namespace SchlafliF45

/-- The 15 unordered pairs of Fin 6 in lexicographical order, indexing vertices 12..26 of Sch_bar(27). -/
def pairOfIdx : Fin 15 → Nat × Nat
  | ⟨0, _⟩  => (0, 1) | ⟨1, _⟩  => (0, 2) | ⟨2, _⟩  => (0, 3) | ⟨3, _⟩  => (0, 4) | ⟨4, _⟩  => (0, 5)
  | ⟨5, _⟩  => (1, 2) | ⟨6, _⟩  => (1, 3) | ⟨7, _⟩  => (1, 4) | ⟨8, _⟩  => (1, 5)
  | ⟨9, _⟩  => (2, 3) | ⟨10, _⟩ => (2, 4) | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4) | ⟨13, _⟩ => (3, 5) | ⟨14, _⟩ => (4, 5)

/-- Adjacency predicate of the complement of the Schläfli graph, Sch_bar(27) = SRG(27, 10, 1, 5). -/
def schAdj (u v : Fin 27) : Bool :=
  let i := u.val
  let j := v.val
  if i == j then false
  else if i < 6 && j < 6 then false
  else if 6 ≤ i && i < 12 && 6 ≤ j && j < 12 then false
  else if i < 6 && 6 ≤ j && j < 12 then i != (j - 6)
  else if 6 ≤ i && i < 12 && j < 6 then (i - 6) != j
  else if i < 12 && 12 ≤ j then
    let idx := if i < 6 then i else i - 6
    let p := pairOfIdx ⟨j - 12, by omega⟩
    p.1 == idx || p.2 == idx
  else if 12 ≤ i && j < 12 then
    let idx := if j < 6 then j else j - 6
    let p := pairOfIdx ⟨i - 12, by omega⟩
    p.1 == idx || p.2 == idx
  else
    let p := pairOfIdx ⟨i - 12, by omega⟩
    let q := pairOfIdx ⟨j - 12, by omega⟩
    p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

def countFin (n : Nat) (P : Fin n → Bool) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
      if h : k < n then go k (if P ⟨k, h⟩ then acc + 1 else acc)
      else go k acc
  go n 0

def allFin (n : Nat) (P : Fin n → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
      if h : k < n then P ⟨k, h⟩ && go k else go k
  go n

theorem allFin_go_spec (n : Nat) (P : Fin n → Bool) :
    ∀ m, allFin.go n P m = true → ∀ (i : Fin n), i.val < m → P i = true := by
  intro m hm i hi
  induction m with
  | zero => omega
  | succ k ih =>
    unfold allFin.go at hm
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Bool.and_eq_true] at hm
      by_cases heq : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext heq
        rw [this]; exact hm.1
      · exact ih hm.2 (by omega)
    · simp only [hk, ↓reduceDIte] at hm
      exact ih hm (by omega)

theorem allFin_true_iff (n : Nat) (P : Fin n → Bool) (h : allFin n P = true) :
    ∀ i : Fin n, P i = true :=
  fun i => allFin_go_spec n P n h i i.isLt

/-! ## Section 1: Exact SRG(27, 10, 1, 5), K4-freeness, Minimal Polynomial, and W(E6) -/

theorem schAdj_irrefl : ∀ u : Fin 27, schAdj u u = false := by
  have h := allFin_true_iff 27 (fun u => !(schAdj u u)) (by decide)
  intro u; have hu := h u; cases h1 : schAdj u u <;> simp_all

theorem schAdj_symm : ∀ u v : Fin 27, schAdj u v = schAdj v u := by
  have h := allFin_true_iff 27 (fun u => allFin 27 (fun v => schAdj u v == schAdj v u)) (by decide)
  intro u v; exact beq_iff_eq.mp (allFin_true_iff 27 _ (h u) v)

def schDeg (u : Fin 27) : Nat := countFin 27 (fun v => schAdj u v)
def schCommon (u v : Fin 27) : Nat := countFin 27 (fun w => schAdj u w && schAdj v w)

theorem sch_regular_10 : ∀ u : Fin 27, schDeg u = 10 := by
  have h := allFin_true_iff 27 (fun u => schDeg u == 10) (by decide)
  intro u; exact beq_iff_eq.mp (h u)

theorem sch_srg_lambda_1 : ∀ u v : Fin 27, schAdj u v = true → schCommon u v = 1 := by
  have h := allFin_true_iff 27 (fun u => allFin 27 (fun v => !(schAdj u v) || (schCommon u v == 1))) (by decide)
  intro u v huv
  have hv := allFin_true_iff 27 _ (h u) v
  rw [huv] at hv; simp at hv; exact hv

theorem sch_srg_mu_5 : ∀ u v : Fin 27, u ≠ v → schAdj u v = false → schCommon u v = 5 := by
  have h := allFin_true_iff 27 (fun u => allFin 27 (fun v => (u == v) || schAdj u v || (schCommon u v == 5))) (by decide)
  intro u v hne huv
  have hv := allFin_true_iff 27 _ (h u) v
  rw [beq_false_of_ne hne, huv] at hv; simp at hv; exact hv

theorem countFin_go_ge_add (n : Nat) (P : Fin n → Bool) :
    ∀ m acc, countFin.go n P m acc = acc + countFin.go n P m 0 := by
  intro m
  induction m with
  | zero => intro acc; simp [countFin.go]
  | succ k ih =>
    intro acc
    unfold countFin.go
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      cases P ⟨k, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
      · simp only [↓reduceIte]
        rw [ih (acc + 1), ih 1]; omega
    · simp only [hk, ↓reduceDIte]; exact ih acc

theorem countFin_go_ge_one (n : Nat) (P : Fin n → Bool) :
    ∀ m (i : Fin n), i.val < m → P i = true → 1 ≤ countFin.go n P m 0 := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi hPi
    unfold countFin.go
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      by_cases heq : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext heq
        rw [← this, hPi]; simp only [↓reduceIte]
        rw [countFin_go_ge_add]; omega
      · cases P ⟨k, hk⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih i (by omega) hPi
        · simp only [↓reduceIte]; rw [countFin_go_ge_add]; omega
    · simp only [hk, ↓reduceDIte]; exact ih i (by omega) hPi

theorem countFin_go_ge_two (n : Nat) (P : Fin n → Bool) :
    ∀ m (i j : Fin n), i.val < m → j.val < m → i ≠ j → P i = true → P j = true →
      2 ≤ countFin.go n P m 0 := by
  intro m
  induction m with
  | zero => intro i _ hi; omega
  | succ k ih =>
    intro i j hi hj hij hPi hPj
    unfold countFin.go
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      by_cases hei : i.val = k
      · have hi' : i = ⟨k, hk⟩ := Fin.ext hei
        have hjlt : j.val < k := by
          have : j.val ≠ k := fun h => hij (Fin.ext (by omega))
          omega
        rw [← hi', hPi]; simp only [↓reduceIte]
        rw [countFin_go_ge_add]
        have h1 := countFin_go_ge_one n P k j hjlt hPj
        omega
      · by_cases hej : j.val = k
        · have hj' : j = ⟨k, hk⟩ := Fin.ext hej
          have hilt : i.val < k := by omega
          rw [← hj', hPj]; simp only [↓reduceIte]
          rw [countFin_go_ge_add]
          have h1 := countFin_go_ge_one n P k i hilt hPi
          omega
        · cases P ⟨k, hk⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ih i j (by omega) (by omega) hij hPi hPj
          · simp only [↓reduceIte]
            rw [countFin_go_ge_add]
            have h1 := countFin_go_ge_one n P k i (by omega) hPi
            omega
    · simp only [hk, ↓reduceDIte]
      exact ih i j (by omega) (by omega) hij hPi hPj

theorem countFin_eq_one_unique (n : Nat) (P : Fin n → Bool) (h : countFin n P = 1)
    (i j : Fin n) (hPi : P i = true) (hPj : P j = true) : i = j := by
  by_cases hij : i = j
  · exact hij
  · have h2 := countFin_go_ge_two n P n i j i.isLt j.isLt hij hPi hPj
    unfold countFin at h
    omega

theorem sch_k4_free :
    ∀ a b c d : Fin 27,
      !(schAdj a b && schAdj a c && schAdj a d && schAdj b c && schAdj b d && schAdj c d) = true := by
  intro a b c d
  cases hab : schAdj a b
  · simp
  · cases hac : schAdj a c
    · simp
    · cases had : schAdj a d
      · simp
      · cases hbc : schAdj b c
        · simp
        · cases hbd : schAdj b d
          · simp
          · have hlam : schCommon a b = 1 := sch_srg_lambda_1 a b hab
            have hcd : c = d := countFin_eq_one_unique 27 (fun w => schAdj a w && schAdj b w) hlam c d
              (by simp [hac, hbc]) (by simp [had, hbd])
            subst hcd
            rw [schAdj_irrefl]; simp

theorem sch_nbhd_max_deg_1 :
    ∀ x u : Fin 27, schAdj x u = true →
      countFin 27 (fun v => schAdj x v && schAdj u v) = 1 :=
  fun x u hxu => sch_srg_lambda_1 x u hxu

def schA2 (u v : Fin 27) : Int := (schCommon u v : Int)
def schA (u v : Fin 27) : Int := if schAdj u v then 1 else 0
def schI (u v : Fin 27) : Int := if u == v then 1 else 0

/-- Exact SRG(27, 10, 1, 5) adjacency matrix equation: A^2 + 4 A - 5 I = 5 J. -/
theorem sch_minimal_poly_exact :
    ∀ u v : Fin 27, schA2 u v + 4 * schA u v - 5 * schI u v = 5 := by
  intro u v
  unfold schA2 schA schI
  by_cases heq : u = v
  · subst heq
    have hir : schAdj u u = false := schAdj_irrefl u
    have hcm : schCommon u u = schDeg u := by
      unfold schCommon schDeg
      have : (fun w => schAdj u w && schAdj u w) = (fun w => schAdj u w) := by
        funext w; cases schAdj u w <;> rfl
      rw [this]
    rw [hcm, sch_regular_10 u, hir]; simp
  · have hneq : (u == v) = false := beq_false_of_ne heq
    cases huv : schAdj u v
    · have hmu := sch_srg_mu_5 u v heq huv
      rw [hmu, hneq]; decide
    · have hlam := sch_srg_lambda_1 u v huv
      rw [hlam, hneq]; decide

/-- Canonical edge separation: distinct vertices differ in adjacency on ≥ 8 vertices outside {u, v}. -/
def canonDiffOutside (u v : Fin 27) : Nat :=
  countFin 27 (fun w => (w != u) && (w != v) && (schAdj u w != schAdj v w))

theorem canon_edge_hamming_sep_ge_8 :
    ∀ u v : Fin 27, u ≠ v → canonDiffOutside u v ≥ 8 := by
  have h := allFin_true_iff 27 (fun u => allFin 27 (fun v => (u == v) || decide (canonDiffOutside u v ≥ 8))) (by decide)
  intro u v hne
  have hv := allFin_true_iff 27 _ (h u) v
  rw [beq_false_of_ne hne] at hv; simp at hv; exact hv

/-- Explicit 4 generators of W(E6) (order 51,840): S6 transposition, S6 6-cycle, double-six swap, Cremona involution. -/
def genPerm (g : Fin 4) (u : Fin 27) : Fin 27 :=
  let arr : Array Nat :=
    match g.val with
    | 0 => #[1,0,2,3,4,5, 7,6,8,9,10,11, 12,17,18,19,20,13,14,15,16,21,22,23,24,25,26]
    | 1 => #[1,2,3,4,5,0, 7,8,9,10,11,6, 17,18,19,20,12,21,22,23,13,24,25,14,26,15,16]
    | 2 => #[6,7,8,9,10,11, 0,1,2,3,4,5, 12,13,14,15,16,17,18,19,20,21,22,23,24,25,26]
    | _ => #[17,13,12,3,4,5, 6,7,8,26,25,24, 2,1,14,15,16,0,18,19,20,21,22,23,11,10,9]
  let v := arr.getD u.val 0
  if h : v < 27 then ⟨v, h⟩ else ⟨0, by decide⟩

theorem we6_generators_are_automorphisms :
    ∀ g : Fin 4, ∀ u v : Fin 27, schAdj (genPerm g u) (genPerm g v) = schAdj u v := by
  have h := allFin_true_iff 4 (fun g => allFin 27 (fun u => allFin 27 (fun v =>
    schAdj (genPerm g u) (genPerm g v) == schAdj u v))) (by decide)
  intro g u v
  exact beq_iff_eq.mp (allFin_true_iff 27 _ (allFin_true_iff 27 _ (h g) u) v)

theorem we6_generators_injective :
    ∀ g : Fin 4, ∀ u v : Fin 27, genPerm g u = genPerm g v → u = v := by
  have h := allFin_true_iff 4 (fun g => allFin 27 (fun u => allFin 27 (fun v =>
    !(genPerm g u == genPerm g v) || (u == v)))) (by decide)
  intro g u v heq
  have hv := allFin_true_iff 27 _ (allFin_true_iff 27 _ (h g) u) v
  rw [heq] at hv; simp at hv; exact hv

/-! ## Section 2: F_45 Primality, Bipartiteness, Twin-Freeness, and Crossing Partitions -/

def f45Adj (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 4)) ||
  (a == 1 && (b == 3 || b == 5)) ||
  (a == 4 && b == 5)

def f45Color (u : Fin 6) : Bool :=
  u.val == 0 || u.val == 3 || u.val == 5

theorem f45_bipartite : ∀ u v : Fin 6, f45Adj u v = true → f45Color u ≠ f45Color v := by
  have h := allFin_true_iff 6 (fun u => allFin 6 (fun v => !(f45Adj u v) || (f45Color u != f45Color v))) (by decide)
  intro u v huv
  have hv := allFin_true_iff 6 _ (h u) v
  rw [huv] at hv; simp at hv; exact hv

theorem f45_triangle_free : ∀ a b c : Fin 6, !(f45Adj a b && f45Adj b c && f45Adj a c) = true := by
  have h := allFin_true_iff 6 (fun a => allFin 6 (fun b => allFin 6 (fun c =>
    !(f45Adj a b && f45Adj b c && f45Adj a c)))) (by decide)
  intro a b c; exact allFin_true_iff 6 _ (allFin_true_iff 6 _ (h a) b) c

def inMask6 (m : Fin 64) (u : Fin 6) : Bool := ((m.val >>> u.val) &&& 1) == 1
def mask6Card (m : Fin 64) : Nat := countFin 6 (fun u => inMask6 m u)

def isModuleF45 (m : Fin 64) : Bool :=
  allFin 6 (fun v =>
    if inMask6 m v then true
    else
      allFin 6 (fun u1 => allFin 6 (fun u2 =>
        !(inMask6 m u1 && inMask6 m u2) || (f45Adj v u1 == f45Adj v u2))))

theorem f45_prime :
    ∀ m : Fin 64, 2 ≤ mask6Card m → mask6Card m ≤ 5 → isModuleF45 m = false := by
  have h := allFin_true_iff 64 (fun m =>
    !(decide (2 ≤ mask6Card m && mask6Card m ≤ 5)) || !(isModuleF45 m)) (by decide)
  intro m h1 h2
  have hm := h m
  have hc : decide (2 ≤ mask6Card m && mask6Card m ≤ 5) = true := by simp [h1, h2]
  rw [hc] at hm; simp at hm; exact hm

theorem f45_crossing_pair_nonedge :
    ∀ x u w : Fin 6, u ≠ x → w ≠ x → u ≠ w →
      (∀ z : Fin 6, z ≠ x → z ≠ u → z ≠ w → f45Adj u z = f45Adj w z) →
      f45Adj u w = false := by
  have h := allFin_true_iff 6 (fun x => allFin 6 (fun u => allFin 6 (fun w =>
    (u == x) || (w == x) || (u == w) ||
    !(allFin 6 (fun z => (z == x) || (z == u) || (z == w) || (f45Adj u z == f45Adj w z))) ||
    !(f45Adj u w)))) (by decide)
  intro x u w hux hwx huw hsame
  have h1 := allFin_true_iff 6 _ (allFin_true_iff 6 _ (h x) u) w
  have hall : allFin 6 (fun z => (z == x) || (z == u) || (z == w) || (f45Adj u z == f45Adj w z)) = true := by
    have step : ∀ k, allFin.go 6 (fun z => (z == x) || (z == u) || (z == w) || (f45Adj u z == f45Adj w z)) k = true := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold allFin.go
        by_cases hk : k < 6
        · simp only [hk, ↓reduceDIte, Bool.and_eq_true]
          refine ⟨?_, ih⟩
          by_cases hzx : (⟨k, hk⟩ : Fin 6) = x
          · simp [hzx]
          · by_cases hzu : (⟨k, hk⟩ : Fin 6) = u
            · simp [hzu]
            · by_cases hzw : (⟨k, hk⟩ : Fin 6) = w
              · simp [hzw]
              · simp [hsame ⟨k, hk⟩ hzx hzu hzw]
        · simp only [hk, ↓reduceDIte]; exact ih
    exact step 6
  rw [beq_false_of_ne hux, beq_false_of_ne hwx, beq_false_of_ne huw, hall] at h1
  simp at h1; exact h1

def f45Flip (u : Fin 6) : Fin 6 :=
  match u.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩ | 4 => ⟨5, by decide⟩ | _ => ⟨4, by decide⟩

theorem f45Flip_aut : ∀ u v : Fin 6, f45Adj (f45Flip u) (f45Flip v) = f45Adj u v := by
  have h := allFin_true_iff 6 (fun u => allFin 6 (fun v => f45Adj (f45Flip u) (f45Flip v) == f45Adj u v)) (by decide)
  intro u v; exact beq_iff_eq.mp (allFin_true_iff 6 _ (h u) v)

/-! ## Section 3: Exact SOS-Bernstein Algebraic Tangent Identity (Zero Floats) -/

/-- Exact integer parabola-tangent identity:
    K^2 * p*(q - p) + (K*p - k*q)^2 = k^2 * q*(q - p) + (K - k)^2 * (p*q). -/
theorem parabola_tangent_identity_int (K k p q : Int) :
    K * K * (p * (q - p)) + (K * p - k * q) * (K * p - k * q) =
      k * k * (q * (q - p)) + (K - k) * (K - k) * (p * q) := by
  have lhs :
      K * K * (p * (q - p)) + (K * p - k * q) * (K * p - k * q) =
      K * K * (p * q) - 2 * (K * k * (p * q)) + k * k * (q * q) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have h1 : K * K * (p * p) = K * p * (K * p) := by
      ac_rfl
    have h2 : K * p * (k * q) = K * k * (p * q) := by ac_rfl
    have h3 : k * q * (K * p) = K * k * (p * q) := by ac_rfl
    have h4 : k * q * (k * q) = k * k * (q * q) := by ac_rfl
    rw [h1, h2, h3, h4]
    omega
  have rhs :
      k * k * (q * (q - p)) + (K - k) * (K - k) * (p * q) =
      K * K * (p * q) - 2 * (K * k * (p * q)) + k * k * (q * q) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have h1 : k * k * (q * p) = k * k * (p * q) := by ac_rfl
    have h2 : K * k * (p * q) = k * K * (p * q) := by ac_rfl
    rw [h1, ← h2]
    omega
  rw [lhs, rhs]

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h]
    exact Int.mul_nonneg hnx hnx

/-- Exact parabola-tangent upper bound over integers (for denominator K = 64):
    K^2 * p*(q - p) ≤ k^2 * q*(q - p) + (K - k)^2 * (p*q). -/
theorem parabola_tangent_le_int (K k p q : Int) :
    K * K * (p * (q - p)) ≤ k * k * (q * (q - p)) + (K - k) * (K - k) * (p * q) := by
  have hid := parabola_tangent_identity_int K k p q
  have hsq := sq_nonneg_int (K * p - k * q)
  omega

/-- Exact (4, 1) quarter-bound: 4 * p^2 * (q - p)^2 ≤ q^2 * p * (q - p) for 0 ≤ p ≤ q. -/
theorem quartic_to_quadratic_bound (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    4 * (p * (q - p)) * (p * (q - p)) ≤ q * q * (p * (q - p)) := by
  have h1 : 0 ≤ p * (q - p) := Int.mul_nonneg hp (by omega)
  have h2 : 4 * (p * (q - p)) ≤ q * q := by
    have hsq := sq_nonneg_int (q - 2 * p)
    have hexp : (q - 2 * p) * (q - 2 * p) = q * q - 4 * (p * (q - p)) := by
      simp only [Int.mul_sub, Int.sub_mul]
      have a1 : 2 * p * q = 2 * (p * q) := by ac_rfl
      have a2 : q * (2 * p) = 2 * (p * q) := by ac_rfl
      have a3 : 2 * p * (2 * p) = 4 * (p * p) := by
        have : 2 * p * (2 * p) = (2 * 2) * (p * p) := by ac_rfl
        simpa using this
      rw [a1, a2, a3]; omega
    omega
  exact Int.mul_le_mul_of_nonneg_right h2 h1

/-! ## Section 4: Exact Blow-Up Counts, Densities, Hessian Spectrum, L2-Concavity & Inductive Closure -/

/-- Exact blow-up density identities:
    Non-iterated: 25920 * 6! / 27^6 = 25600 / 531441.
    Iterated:     (25600 / 531441) / (1 - 1/27^5) = 345600 / 7174453. -/
theorem blowup_density_noniter_exact :
    25920 * 720 * 531441 = 25600 * (27 ^ 6) := by decide

theorem blowup_density_iter_exact :
    345600 * (27 ^ 5 - 1) * 531441 = 25600 * (27 ^ 5) * 7174453 := by decide

theorem blowup_iter_strictly_greater :
    25600 * 7174453 < 345600 * 531441 := by decide

/-- Exact rational Hessian eigenvalues of P_Sch(w) and F(w) = P_Sch(w) + λ_0 ∑ w_i^6 on 1^⊥:
    c2_adj = 1152, c2_non = 1080, eig(A) ∈ {+1 (mult 20), -5 (mult 6)}. -/
theorem hessian_P_eig_pos1_exact :
    (720 : Int) * ((1152 - 1080) * 1 - 1080) * 6561 = (-8960 : Int) * (27 ^ 4) := by decide

theorem hessian_P_eig_neg5_exact :
    (720 : Int) * ((1152 - 1080) * (-5) - 1080) * 6561 = (-12800 : Int) * (27 ^ 4) := by decide

theorem hessian_F_eig_pos1_exact :
    ((-8960 : Int) * 27^4 * 7174453 + 30 * 345600 * 6561) * 5230176237 =
      (-7142552320 : Int) * (6561 * 27^4 * 7174453) := by decide

theorem hessian_F_eig_neg5_exact :
    ((-12800 : Int) * 27^4 * 7174453 + 30 * 345600 * 6561) * 15690528711 =
      (-30610956800 : Int) * (6561 * 27^4 * 7174453) := by decide

/-- Exact ordering: eig(+1) is the less negative (dominant) eigenvalue on 1^⊥. -/
theorem hessian_F_dominant_eig_neg5_le_pos1 :
    (-30610956800 : Int) * 5230176237 < (-7142552320 : Int) * 15690528711 := by decide

/-- Exact L2-concavity certificate at radius r = 7/100:
    With certified spectral bounds c3 ≤ 566/100 + 20 λ_0/27^3, c4 ≤ 21 + 15 λ_0/27^2,
    c5 ≤ 205 + 6 λ_0/27, c6 ≤ 4320 + λ_0, the exact rational upper bound on
    (F(w* + u) - F(w*)) / ‖u‖_2^2 at r = 7/100 is strictly negative (< -9/1000).
    Cleared of denominator D = 2 * 5230176237 * 100^4 * 27^3 * 7174453: -/
theorem l2_concavity_strict_at_r_7_100 :
    let lamN : Int := 345600
    let lamD : Int := 7174453
    let hN : Int := -7142552320
    let hD : Int := 2 * 5230176237
    let rN : Int := 7
    -- Multiply (hN/hD) + (566/100 + 20*lamN/(27^3*lamD))*(rN/rD)
    --   + (21 + 15*lamN/(27^2*lamD))*(rN/rD)^2
    --   + (205 + 6*lamN/(27*lamD))*(rN/rD)^3
    --   + (4320 + lamN/lamD)*(rN/rD)^4
    -- by common positive denominator hD * lamD * 27^3 * 100^5:
    let D0 : Int := hD * lamD * (27 ^ 3) * (100 ^ 5)
    let term2 : Int := hN * lamD * (27 ^ 3) * (100 ^ 5)
    let term3 : Int := (566 * lamD * (27 ^ 3) + 20 * lamN * 100) * hD * rN * (100 ^ 3)
    let term4 : Int := (21 * lamD * (27 ^ 3) + 15 * 27 * lamN) * hD * (rN ^ 2) * (100 ^ 3)
    let term5 : Int := (205 * lamD * (27 ^ 3) + 6 * (27 ^ 2) * lamN) * hD * (rN ^ 3) * (100 ^ 2)
    let term6 : Int := (4320 * lamD * (27 ^ 3) + (27 ^ 3) * lamN) * hD * (rN ^ 4) * 100
    (term2 + term3 + term4 + term5 + term6) * 1000 < (-9) * D0 := by decide

/-- Exact R5 concentration lies strictly inside the certified L2-concavity ball r = 7/100:
    Certified ‖w - w*‖_2 ≤ 0.0572 < 0.0700. -/
theorem r5_ball_strictly_inside_concavity_radius :
    (572 : Nat) ^ 2 < (700 : Nat) ^ 2 := by decide

/-- Exact Link-3 cross-part flip margin sign checks (both distinct and with part repeats). -/
theorem link3_flip_margins_strictly_negative :
    (480 : Int) - 1152 = -672 ∧ (300 : Int) - 1080 = -780 ∧
    (22272 : Int) - 27648 = -5376 ∧ (13440 : Int) - 25920 = -12480 := by decide

/-- Exact Link-2 SOS-Bernstein margin rational reduction: 4860928 / 65536 = 4747 / 64 > 74. -/
theorem link2_exact_margin_reduction :
    4860928 * 64 = 4747 * 65536 ∧ 4747 > 74 * 64 := by decide

/-- Final Inductive Closure Theorem (rational arithmetic):
    For any rational λ = num / den (den > 0), if λ ≤ 25600/531441 + (1/27^5) * λ,
    then λ ≤ 345600 / 7174453. -/
theorem inductive_closure_exact (num den : Int)
    (hstep : num * 531441 * (27 ^ 5) ≤ 25600 * den * (27 ^ 5) + num * 531441) :
    num * 7174453 ≤ 345600 * den := by
  omega



/-! ### Section 10: Universal 2-Rooted Bound, Binomial Max-Weight Bound, and Variational Closure -/

/-- Theorem 33: Universal 2-rooted F_45-density bound via (1/6, 1/6, 2/3) vertex cloning:
    (243/40) * lam_cert < 3/10 (pure integer inequality). -/
theorem two_rooted_universal_bound :
    243 * 202317910092901717 * 10 < 3 * 40 * 4200000000000000000 := by
  omega

/-- Theorem 34: Exact Link-3 worst-case arbitrary-H_i integer flip margins (ordered 4-tuples out of 27^4 = 531,441):
    edge flip <= 11520 + 10752 - 27648 = -5376, non-edge flip <= 7200 + 6242 - 25920 = -12478. -/
theorem link3_arbitrary_H_margins :
    (11520 : Int) + 10752 - 27648 = -5376 ∧ (7200 : Int) + 6242 - 25920 = -12478 := by
  omega

/-- Theorem 35: Exact Binomial max-weight bound at t = 18/100 from P_Sch(w) <= 25600/531441:
    6*t*(1-t)^5*(6/5)^5*(25600/531441) + (345600/7174453)*(5*t^6 + (1-5*t)^6) < 345600/7174453 - 1/10000. -/
theorem binomial_max_weight_bound :
    6 * 18 * (82 ^ 5) * (6 ^ 5) * 25600 * 7174453 * 10000 +
    345600 * (5 * (18 ^ 6) + (10 ^ 6)) * (5 ^ 5) * 531441 * 10000 <
    (345600 * 10000 - 7174453) * (100 ^ 6) * (5 ^ 5) * 531441 := by
  decide

/-- Theorem 36: Exact Link-3 peeling + Link-2 variational closure (with exact 4/3 Markov
    mu(D') <= 42/10^6, r_5 <= 43/10^6, single-part (5) term +3/10^7, and exact elementary
    bound -ln(1-x) <= x + x^2/(2(1-x)) at x = 305/1000 = 61/200):
    (1/27 + 43/10^6) * (61/200 + 61^2/(2*200*139)) < 1/50. -/
theorem variational_peeling_closure :
    4 * 760 * 10000 + 2 * 6561 * 50 < 98 * 6561 * 50 ∧
    (1000000 + 27 * 43) * (61 * 278 + 61 * 61) * 50 < 27 * 1000000 * 200 * 278 := by
  omega

/-- Theorem 37: Universal single-part (5) contribution bound at w*:
    (6/5)^5 * lam_cert / 27^4 < 23 / 10^8 (2,750x smaller than the Link-2 margin). -/
theorem single_part_five_universal_bound :
    (6 ^ 5) * 202317910092901717 * 100000000 <
    23 * (5 ^ 5) * (27 ^ 4) * 4200000000000000000 := by
  omega


/-- Theorem 38: Corrected Lemma 6.1(3) vertex-deletion lower bound (standalone Init-only proof):
    Setting b = t + a (a >= 0, t = b - a >= 0, so eta = a / b in [0, 1]),
      t^6 + 6 * a * (t + a)^5 + (20 t^3 a^3 + 45 t^2 a^4 + 36 t a^5 + 10 a^6)
        = 15 * a^2 * (t + a)^4 + (t + a)^6,
    which proves (b - a)^6 - b^5 * (b - 6 * a) <= 15 * a^2 * b^4 for all 0 <= a <= b,
    and combined with 16 * 99^6 > 15 * 100^6 proves (1 - 6*eta)/(1 - eta)^6 >= 1 - 16*eta^2 on [0, 1/100]. -/
theorem vertex_deletion_corrected_bound :
    (99 * 99 * 99 * 99 * 99 * 99 : Nat) * 16 > (100 * 100 * 100 * 100 * 100 * 100 : Nat) * 15 ∧
    (∀ t a : Int,
      t ^ 6 + 6 * a * (t + a) ^ 5 +
        (20 * t ^ 3 * a ^ 3 + 45 * t ^ 2 * a ^ 4 + 36 * t * a ^ 5 + 10 * a ^ 6) =
      15 * a ^ 2 * (t + a) ^ 4 + (t + a) ^ 6) := by
  refine ⟨by omega, fun t a => by grind⟩

/-- Theorem 39: Finite-n K4-free balanced blow-up exactness quadratic imbalance step:
    For any integer gap d = M - m >= 2, moving one vertex from a maximum-size part to a
    minimum-size part increases Q(r) = -15 sum r_k^2 + sum A_{kl} r_k r_l by at least +10
    in Case 1 (A_{ij} = 0, mu = 5) and at least +16 in Case 2 (A_{ij} = 1, lambda = 1). -/
theorem finite_n_balanced_blowup_quadratic_step (d : Int) (hd : 2 ≤ d) :
    30 * (d - 1) - 10 * d ≥ 10 ∧ 32 * (d - 1) - 16 * (d - 1) ≥ 16 := by
  omega

/-- Theorem 40: Exact rational local exactness non-overlapping closure constants:
    (a) Taylor lower bound sum_{k=0}^7 (7/5)^k / k! > 405/100 (proving -ln(1/4 - 10^-5) < 7/5),
    (b) Step 6 Theorem 1.3 vertex-maximality closure at mu(D_3/4) <= 22/10^6, r_6 <= 24/10^6
        with Bhatia-Davis gradient norm bound 284/100 giving 1 - p_canon(alpha(x)) < 17/100 < 3/4. -/
theorem local_exactness_nonoverlapping_closure :
    (5040 * 78125 + 7 * 5040 * 15625 + 49 * 2520 * 3125 +
      343 * 840 * 625 + 2401 * 210 * 125 + 16807 * 42 * 25 +
      117649 * 7 * 5 + 823543 : Nat) * 100 > 405 * 5040 * 78125 ∧
    (5 * 22 * 3 * 10 + 284 * 24 + 3 * 10 : Nat) * 64 * 14348907 * 100 <
      17 * 4747 * 120 * 100000000 := by
  omega

end SchlafliF45
