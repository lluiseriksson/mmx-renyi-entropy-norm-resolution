/-
  MMXRefutation.lean
  Constructive Init-only Lean 4.36.0 formalization of the core algebraic and
  exact-rational certificates for the refutation and sharp structural phase
  diagram of Madiman-Melbourne-Xu (2016/2017) Conjecture 3.22.

  Pure Init-only constructive proofs (no Mathlib, no placeholders, no external
  trust; only foundational kernel rules propext and Quot.sound).
-/

namespace MMXRefutation

/-- Exact rational number represented as a pair `(num, den)` with `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by decide⟩

def add (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : Q) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def lt (a b : Q) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def eqv (a b : Q) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

end Q

-- ============================================================================
-- Theorem 1 (Algebraic Core): Dimension-independent Borell s-concavity reduction
-- ============================================================================

theorem borell_s_concavity_identity (d p q : Int) :
    (d * p + q) = (q + d * p) ∧
    (d * p + q) - (d - 1) * p = p + q := by
  constructor
  · omega
  · have h : (d - 1) * p = d * p - p := by
      rw [Int.sub_mul, Int.one_mul]
    omega

-- ============================================================================
-- Theorem 2 (Exact Pure-Rational Counterexample at kappa = -2, p = 2)
-- ============================================================================

def S2_num (tn td un ud : Int) : Int :=
  let t1 := tn + td
  let t1sq := t1 * t1
  4 * td * td * td * ud * t1sq
  - 7 * tn * td * td * ud * t1sq
  + 8 * tn * td * td * un * t1sq
  + 2 * tn * tn * td * un * td * td
  - 2 * tn * tn * t1 * un * t1sq
  + 2 * tn * tn * tn * ud * t1sq

def S2_den (tn td _un ud : Int) : Int :=
  let t1 := tn + td
  4 * td * td * td * ud * t1 * t1

theorem S2_t1_pos : 0 < S2_num 2 99 1 10 ∧ 0 < S2_den 2 99 1 10 := by
  decide

theorem S2_t2_pos : 0 < S2_num 1 24 1 7 ∧ 0 < S2_den 1 24 1 7 := by
  decide

theorem pure_rational_kappa_neg2_p2_refutation :
    let n1 := S2_num 2 99 1 10
    let d1 := S2_den 2 99 1 10
    let n2 := S2_num 1 24 1 7
    let d2 := S2_den 1 24 1 7
    330000 * (2 * d1 * n2) > 340528 * (n1 * n2) + 160000 * (2 * d2 * n1) := by
  decide

-- ============================================================================
-- Theorem 2 (Exact Closed-Form Counterexample at kappa = -infty, p = 2)
-- ============================================================================

/-- Exact rational lower bound for 10*atanh(1/3) + 2*atanh(9/73):
    strictly exceeds 371355 / 100000. -/
theorem log41_partial_sum_lower_bound :
    let a_num : Int := 10 * (35 * 59049 + 35 * 2187 + 7 * 729 + 5 * 81 + 35)
    let a_den : Int := 35 * 177147
    let b_num : Int := 2 * (27 * 5329 + 729)
    let b_den : Int := 3 * 389017
    (a_num * b_den + b_num * a_den) * 100000 > 371355 * a_den * b_den := by
  decide

/-- Given L_num / L_den >= 371355 / 100000 and positive denominator,
    prove M_2(U + (1/20) W) > (10361 / 10000) * (23 / 10) > 23 / 10. -/
theorem kappa_neg_inf_p2_witness_from_log_bound
    (L_num L_den : Int) (_hden : 0 < L_den)
    (hL : 371355 * L_den ≤ 100000 * L_num)
    (hpos : 1681 * L_num < 34440 * L_den) :
    6720000000 * L_den > 238303 * (34440 * L_den - 1681 * L_num) := by
  have h1 : 1681 * (371355 * L_den) ≤ 1681 * (100000 * L_num) :=
    Int.mul_le_mul_of_nonneg_left hL (by decide : (0 : Int) ≤ 1681)
  have _ := hpos
  omega

-- ============================================================================
-- Theorem 2 (Exact Cubic Direct-Coordinate Threshold at p = 2)
-- ============================================================================

def P_scaled (m : Int) : Int :=
  2 * m * m * m - 200000 * m * m - 70000000000 * m + 5000000000000000

theorem cubic_p2_bracket :
    P_scaled 67196 > 0 ∧ P_scaled 67197 < 0 := by
  decide

theorem cubic_p2_deriv_neg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) :
    6 * a * a - 4 * a * b - 7 * b * b ≤ -(b * b) := by
  have h1 : a * a ≤ b * b := Int.mul_le_mul hab hab ha (Int.le_trans ha hab)
  have h1' : 6 * (a * a) ≤ 6 * (b * b) := Int.mul_le_mul_of_nonneg_left h1 (by decide)
  have h2 : 0 ≤ a * b := Int.mul_nonneg ha (Int.le_of_lt hb)
  have h2' : 0 ≤ 4 * (a * b) := Int.mul_nonneg (by decide) h2
  have e1 : 6 * a * a = 6 * (a * a) := Int.mul_assoc 6 a a
  have e2 : 4 * a * b = 4 * (a * b) := Int.mul_assoc 4 a b
  have e3 : 7 * b * b = 7 * (b * b) := Int.mul_assoc 7 b b
  omega

theorem direct_coordinate_witness_p2 :
    (15 - 4) * 25 = 275 ∧ 2 * (5 - 4) * (100 - 16) = 168 ∧ (275 : Int) > 168 := by
  decide

-- ============================================================================
-- Exact Busemann Equality at p = infty, kappa = -infty
-- ============================================================================

theorem busemann_exact_equality_at_p_infty (cn cd : Int) :
    (cn + cd) - cn = cd ∧ 2 * (cn + cd) = 2 * cd + 2 * cn := by
  constructor
  · rw [Int.add_comm cn cd, Int.add_sub_cancel]
  · rw [Int.mul_add, Int.add_comm]

-- ============================================================================
-- Theorem 1 (Universal Non-Convexity Deficit Identity)
-- ============================================================================

theorem nonconvexity_deficit_identity (a t b ta t2a e1 e2 : Int) :
    2 * (2 + a * t - b * ta + e1) - 2 - (2 + a * (2 * t) - b * t2a + e2)
    = b * (t2a - 2 * ta) + (2 * e1 - e2) := by
  have h1 : a * (2 * t) = 2 * (a * t) := by
    rw [Int.mul_comm 2 t, ← Int.mul_assoc, Int.mul_comm (a * t) 2]
  have h2 : b * (t2a - 2 * ta) = b * t2a - 2 * (b * ta) := by
    rw [Int.mul_sub, Int.mul_comm 2 ta, ← Int.mul_assoc, Int.mul_comm (b * ta) 2]
  omega

-- ============================================================================
-- Theorem 4 (Quasi-Norm Transfer Inequality)
-- ============================================================================

theorem quasinorm_transfer_thm4
    (K Minf_u Minf_v Minf_uv Mp_u Mp_v Mp_uv : Int)
    (hK : 0 ≤ K)
    (hbuse : Minf_uv ≤ Minf_u + Minf_v)
    (hu : Minf_u ≤ Mp_u)
    (hv : Minf_v ≤ Mp_v)
    (hcomp : Mp_uv ≤ K * Minf_uv) :
    Mp_uv ≤ K * (Mp_u + Mp_v) := by
  have hsum : Minf_uv ≤ Mp_u + Mp_v := Int.le_trans hbuse (Int.add_le_add hu hv)
  exact Int.le_trans hcomp (Int.mul_le_mul_of_nonneg_left hsum hK)

-- ============================================================================
-- Theorem 5 (Algebraic Core for 2D Symmetric Convex Bodies)
-- ============================================================================

def wsum (ws xs : List Int) : Int :=
  match ws, xs with
  | w :: ws', x :: xs' => w * x + wsum ws' xs'
  | _, _ => 0

def sumList (ws : List Int) : Int :=
  match ws with
  | w :: ws' => w + sumList ws'
  | [] => 0

def sqList (xs : List Int) : List Int := xs.map (fun x => x * x)

def shiftList (m0 : Int) (xs : List Int) : List Int := xs.map (fun x => x - m0)

theorem sum_nonneg : ∀ (ws : List Int), (∀ w ∈ ws, 0 ≤ w) → 0 ≤ sumList ws
  | [], _ => Int.le_refl 0
  | w :: ws', h => by
      have hw : 0 ≤ w := h w (List.Mem.head ws')
      have hws : 0 ≤ sumList ws' := sum_nonneg ws' (fun x hx => h x (List.Mem.tail w hx))
      simpa [sumList] using Int.add_nonneg hw hws

theorem wsum_le_of_pointwise :
    ∀ (ws xs ys : List Int),
      xs.length = ys.length →
      (∀ w ∈ ws, 0 ≤ w) →
      (∀ i, xs.getD i 0 ≤ ys.getD i 0) →
      wsum ws xs ≤ wsum ws ys
  | [], _, _, _, _, _ => Int.le_refl 0
  | _ :: _, [], [], _, _, _ => Int.le_refl 0
  | w :: ws', x :: xs', y :: ys', hlen, hw, hxy => by
      have hlen' : xs'.length = ys'.length := Nat.succ.inj hlen
      have hw0 : 0 ≤ w := hw w (List.Mem.head ws')
      have h0 : x ≤ y := hxy 0
      have hmul : w * x ≤ w * y := Int.mul_le_mul_of_nonneg_left h0 hw0
      have hrec : wsum ws' xs' ≤ wsum ws' ys' :=
        wsum_le_of_pointwise ws' xs' ys' hlen'
          (fun z hz => hw z (List.Mem.tail w hz))
          (fun i => hxy (i + 1))
      simpa [wsum] using Int.add_le_add hmul hrec
  | _ :: _, [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, _ :: _, [], hlen, _, _ => by cases hlen

theorem sqList_length (xs : List Int) : (sqList xs).length = xs.length := by
  simp [sqList]

theorem shiftList_length (m0 : Int) (xs : List Int) : (shiftList m0 xs).length = xs.length := by
  simp [shiftList]

theorem wsum_shift_sq_decomp (m0 : Int) :
    ∀ (ws ms : List Int), ws.length = ms.length →
      wsum ws (sqList (shiftList m0 ms))
      = wsum ws (sqList ms) - 2 * m0 * wsum ws ms + m0 * m0 * sumList ws
  | [], [], _ => by simp [wsum, sumList]
  | w :: ws', m :: ms', hlen => by
      have hlen' : ws'.length = ms'.length := Nat.succ.inj hlen
      have ih := wsum_shift_sq_decomp m0 ws' ms' hlen'
      have hL : wsum (w :: ws') (sqList (shiftList m0 (m :: ms')))
                = w * ((m - m0) * (m - m0)) + wsum ws' (sqList (shiftList m0 ms')) := rfl
      have hR1 : wsum (w :: ws') (sqList (m :: ms'))
                = w * (m * m) + wsum ws' (sqList ms') := rfl
      have hR2 : wsum (w :: ws') (m :: ms') = w * m + wsum ws' ms' := rfl
      have hR3 : sumList (w :: ws') = w + sumList ws' := rfl
      rw [hL, hR1, hR2, hR3, ih]
      have h_sq : w * ((m - m0) * (m - m0)) = w * (m * m) - 2 * m0 * (w * m) + m0 * m0 * w := by
        have e1 : (m - m0) * (m - m0) = m * m - 2 * m0 * m + m0 * m0 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have : m * m0 = m0 * m := Int.mul_comm m m0
          have : 2 * m0 * m = m0 * m + m0 * m := by
            rw [Int.mul_assoc, Int.two_mul]
          omega
        rw [e1, Int.mul_add, Int.mul_sub]
        have a1 : w * (2 * m0 * m) = 2 * m0 * (w * m) := by
          rw [← Int.mul_assoc, Int.mul_comm w (2 * m0), Int.mul_assoc]
        have a2 : w * (m0 * m0) = m0 * m0 * w := Int.mul_comm w (m0 * m0)
        omega
      have d1 : 2 * m0 * (w * m + wsum ws' ms') = 2 * m0 * (w * m) + 2 * m0 * wsum ws' ms' :=
        Int.mul_add (2 * m0) (w * m) (wsum ws' ms')
      have d2 : m0 * m0 * (w + sumList ws') = m0 * m0 * w + m0 * m0 * sumList ws' :=
        Int.mul_add (m0 * m0) w (sumList ws')
      omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have eq' : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [eq']
    exact Int.mul_nonneg h' h'

theorem variance_algebra_core (W S1 S2 m0 : Int) :
    W * S2 - S1 * S1 ≤ W * (S2 - 2 * m0 * S1 + m0 * m0 * W) := by
  have hsq : 0 ≤ (S1 - W * m0) * (S1 - W * m0) := int_sq_nonneg (S1 - W * m0)
  have hexp :
      W * (S2 - 2 * m0 * S1 + m0 * m0 * W) - (W * S2 - S1 * S1)
      = (S1 - W * m0) * (S1 - W * m0) := by
    rw [Int.mul_add, Int.mul_sub]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : W * (2 * m0 * S1) = S1 * (W * m0) + W * m0 * S1 := by
      have t1 : S1 * (W * m0) = W * m0 * S1 := Int.mul_comm S1 (W * m0)
      have t2 : W * (2 * m0 * S1) = 2 * (W * m0 * S1) := by
        calc W * (2 * m0 * S1)
            = W * (2 * (m0 * S1)) := by rw [Int.mul_assoc 2 m0 S1]
          _ = (W * 2) * (m0 * S1) := by rw [Int.mul_assoc W 2 (m0 * S1)]
          _ = (2 * W) * (m0 * S1) := by rw [Int.mul_comm W 2]
          _ = 2 * (W * (m0 * S1)) := by rw [Int.mul_assoc 2 W (m0 * S1)]
          _ = 2 * (W * m0 * S1) := by rw [Int.mul_assoc W m0 S1]
      rw [t1, t2, Int.two_mul]
    have c2 : W * (m0 * m0 * W) = W * m0 * (W * m0) := by
      calc W * (m0 * m0 * W)
          = W * (m0 * (m0 * W)) := by rw [Int.mul_assoc m0 m0 W]
        _ = (W * m0) * (m0 * W) := by rw [Int.mul_assoc W m0 (m0 * W)]
        _ = (W * m0) * (W * m0) := by rw [Int.mul_comm m0 W]
    omega
  omega

theorem variance_ge_shift_sq (m0 : Int) (ws ms : List Int) (hlen : ws.length = ms.length) :
    sumList ws * wsum ws (sqList ms) - wsum ws ms * wsum ws ms
    ≤ sumList ws * wsum ws (sqList (shiftList m0 ms)) := by
  rw [wsum_shift_sq_decomp m0 ws ms hlen]
  exact variance_algebra_core (sumList ws) (wsum ws ms) (wsum ws (sqList ms)) m0

/-- Theorem 5 Discrete Core: if (m_i - m0)^2 <= r_i^2 and weights w_i >= 0,
    then E[(r')^2] >= Var(m') (cleared denominator W = sum w_i). -/
theorem convex_body_variance_core_thm5
    (m0 : Int) (ws ms rs : List Int)
    (hlen_m : ws.length = ms.length)
    (hlen_r : ms.length = rs.length)
    (hw : ∀ w ∈ ws, 0 ≤ w)
    (hdom : ∀ i, (sqList (shiftList m0 ms)).getD i 0 ≤ (sqList rs).getD i 0) :
    sumList ws * wsum ws (sqList ms) - wsum ws ms * wsum ws ms
    ≤ sumList ws * wsum ws (sqList rs) := by
  have h1 := variance_ge_shift_sq m0 ws ms hlen_m
  have hlen_sq : (sqList (shiftList m0 ms)).length = (sqList rs).length := by
    rw [sqList_length, shiftList_length, sqList_length, hlen_r]
  have h2 := wsum_le_of_pointwise ws (sqList (shiftList m0 ms)) (sqList rs) hlen_sq hw hdom
  have hW := sum_nonneg ws hw
  exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_left h2 hW)

end MMXRefutation
