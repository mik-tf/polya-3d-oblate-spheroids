/-
  Polya3DOblate/LiftedPrufer.lean
  Standalone zero-Mathlib algebraic proofs of the core three-dimensional
  lifted-Prufer monotonicity, phase-shift, opposite-parity pairing, and
  right-branch Airy parameter inequalities over any OrderedField R.
-/
import Polya3DOblate.OrderedField

namespace Polya3DOblate

section LiftedPruferAlgebra

variable {R : Type} [OrderedField R]

private theorem add_sub_cancel_right (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]

private theorem le_of_add_le_add_left {a b c : R} (h : c + a ≤ c + b) : a ≤ b := by
  have h2 := OrderedField.add_le_add_left (c + a) (c + b) (-c) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add] at h2
  exact h2

private theorem sub_le_sub_left {a b c : R} (h : a ≤ b) : c - b ≤ c - a := by
  have h1 : (0 : R) ≤ b - a := sub_nonneg_of_le h
  have h2 := OrderedField.add_le_add_left 0 (b - a) (c - b) h1
  rw [add_zero] at h2
  have heq : (c - b) + (b - a) = c - a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, OrderedField.add_assoc,
        ← OrderedField.add_assoc (-b) b (-a), OrderedField.add_left_neg, OrderedField.zero_add]
  rw [heq] at h2
  exact h2

/--
  Pointwise angular integrand u-monotonicity:
  With csc2 >= 1 (representing 1 / sin^2 v) and delta >= 0, shifting both tau and h
  by +delta lowers the angular potential integrand pointwise:
    (tau + delta) + fc2 - (h + delta) * csc2 <= tau + fc2 - h * csc2.
  This is the exact algebraic core of I_1(tau + delta; h + delta) <= I_1(tau; h).
-/
theorem angular_integrand_u_mono (tau fc2 h delta csc2 : R)
    (hdelta : (0 : R) ≤ delta) (hcsc : (1 : R) ≤ csc2) :
    (tau + delta) + fc2 - (h + delta) * csc2 ≤ tau + fc2 - h * csc2 := by
  have h1 : delta ≤ delta * csc2 := by
    have hm := mul_le_mul_of_nonneg_left hcsc hdelta
    rw [mul_one] at hm
    exact hm
  have h2 : delta - delta * csc2 ≤ 0 := by
    have hs := add_le_add_right h1 (-(delta * csc2))
    rw [add_right_neg] at hs
    exact hs
  have h3 := OrderedField.add_le_add_left (delta - delta * csc2) 0 (tau + fc2 - h * csc2) h2
  rw [add_zero] at h3
  have heq : (tau + fc2 - h * csc2) + (delta - delta * csc2) =
      (tau + delta) + fc2 - (h + delta) * csc2 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_add]
    rw [OrderedField.add_assoc (tau + fc2) (-(h * csc2)) (delta + -(delta * csc2))]
    rw [add_left_comm (-(h * csc2)) delta (-(delta * csc2))]
    rw [← OrderedField.add_assoc (tau + fc2) delta (-(h * csc2) + -(delta * csc2))]
    rw [OrderedField.add_assoc tau fc2 delta, OrderedField.add_comm fc2 delta,
        ← OrderedField.add_assoc tau delta fc2]
  rw [heq] at h3
  exact h3

/--
  Pointwise radial integrand u-monotonicity:
  If tau_b >= tau_a + delta, delta >= 0, and inv1s2 <= 1 (representing 1 / (1 + s^2)),
  then the radial potential integrand decreases pointwise:
    fs2 - tau_b + (h_a + delta) * inv1s2 <= fs2 - tau_a + h_a * inv1s2.
  This is the exact algebraic core of Y_1(I; u_b) <= Y_1(I; u_a) for u_a <= u_b.
-/
theorem radial_integrand_u_mono (fs2 tau_a tau_b h_a delta inv1s2 : R)
    (hdelta : (0 : R) ≤ delta) (hinv : inv1s2 ≤ 1) (htau : tau_a + delta ≤ tau_b) :
    fs2 - tau_b + (h_a + delta) * inv1s2 ≤ fs2 - tau_a + h_a * inv1s2 := by
  have h1 : fs2 - tau_b ≤ fs2 - (tau_a + delta) := sub_le_sub_left htau
  have h2 : fs2 - tau_b + (h_a + delta) * inv1s2 ≤
      fs2 - (tau_a + delta) + (h_a + delta) * inv1s2 :=
    add_le_add_right h1 _
  have h3 : delta * inv1s2 ≤ delta := by
    have hm := mul_le_mul_of_nonneg_left hinv hdelta
    rw [mul_one] at hm
    exact hm
  have h4 : delta * inv1s2 - delta ≤ 0 := by
    have hs := add_le_add_right h3 (-delta)
    rw [add_right_neg] at hs
    exact hs
  have h5 := OrderedField.add_le_add_left (delta * inv1s2 - delta) 0 (fs2 - tau_a + h_a * inv1s2) h4
  rw [add_zero] at h5
  have heq : (fs2 - tau_a + h_a * inv1s2) + (delta * inv1s2 - delta) =
      fs2 - (tau_a + delta) + (h_a + delta) * inv1s2 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, right_distrib]
    rw [OrderedField.add_assoc (fs2 + -tau_a) (h_a * inv1s2) (delta * inv1s2 + -delta)]
    rw [← OrderedField.add_assoc (h_a * inv1s2) (delta * inv1s2) (-delta)]
    rw [OrderedField.add_comm (h_a * inv1s2 + delta * inv1s2) (-delta)]
    rw [← OrderedField.add_assoc (fs2 + -tau_a) (-delta) (h_a * inv1s2 + delta * inv1s2)]
    rw [OrderedField.add_assoc fs2 (-tau_a) (-delta)]
  rw [heq] at h5
  exact OrderedField.le_trans h2 h5

/--
  Right-branch lifted-Prufer phase shift inequality:
  If Y satisfies the half-slope condition (Y(x) - Y(y) <= (y - x)/2 for x <= y),
  and e_n <= e_star, then:
    Y(n + 2 * e_n) + e_n <= Y(n + 2 * e_star) + e_star.
  Setting e_star = e_up(eps) (or 1/2) gives the unconditional right-branch row cap.
-/
theorem right_branch_shift_bound (Y : R → R) (n e_n e_star : R)
    (h_half_slope : ∀ x y, x ≤ y → Y x - Y y ≤ (y - x) / (ofNatF 2))
    (he : e_n ≤ e_star) :
    Y (n + ofNatF 2 * e_n) + e_n ≤ Y (n + ofNatF 2 * e_star) + e_star := by
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h2ne : ofNatF (R := R) 2 ≠ 0 := ne_zero_of_pos h2pos
  have hxy : n + ofNatF 2 * e_n ≤ n + ofNatF 2 * e_star :=
    OrderedField.add_le_add_left _ _ n (mul_le_mul_of_nonneg_left he (le_of_lt h2pos))
  have hsl := h_half_slope _ _ hxy
  have hdiff : (n + ofNatF 2 * e_star) - (n + ofNatF 2 * e_n) = ofNatF 2 * (e_star - e_n) := by
    rw [sub_eq_add_neg, neg_add, OrderedField.add_assoc n (ofNatF 2 * e_star) (-n + -(ofNatF 2 * e_n))]
    rw [add_left_comm (ofNatF 2 * e_star) (-n) (-(ofNatF 2 * e_n))]
    rw [← OrderedField.add_assoc n (-n), add_right_neg, OrderedField.zero_add]
    rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
  have hdiv : ((n + ofNatF 2 * e_star) - (n + ofNatF 2 * e_n)) / ofNatF 2 = e_star - e_n := by
    rw [hdiff]
    change (ofNatF 2 * (e_star - e_n)) * OrderedField.inv (ofNatF 2) = e_star - e_n
    rw [OrderedField.mul_comm (ofNatF 2), OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel _ h2ne, mul_one]
  rw [hdiv] at hsl
  -- hsl : Y(n + 2*e_n) - Y(n + 2*e_star) <= e_star - e_n
  have hadd := add_le_add_right hsl (Y (n + ofNatF 2 * e_star) + e_n)
  have hlhs : (Y (n + ofNatF 2 * e_n) - Y (n + ofNatF 2 * e_star)) +
      (Y (n + ofNatF 2 * e_star) + e_n) = Y (n + ofNatF 2 * e_n) + e_n := by
    rw [sub_eq_add_neg, OrderedField.add_assoc, ← OrderedField.add_assoc (-(Y _)),
        OrderedField.add_left_neg, OrderedField.zero_add]
  have hrhs : (e_star - e_n) + (Y (n + ofNatF 2 * e_star) + e_n) =
      Y (n + ofNatF 2 * e_star) + e_star := by
    rw [sub_eq_add_neg, OrderedField.add_comm (Y _) e_n, OrderedField.add_assoc,
        ← OrderedField.add_assoc (-e_n) e_n, OrderedField.add_left_neg, OrderedField.zero_add,
        OrderedField.add_comm]
  rw [hlhs, hrhs] at hadd
  exact hadd

/--
  Left-branch opposite-parity pairing inequality:
  Let x = n + 2 * e_0 (so x = 2j + 1 for both even n = 2j with e_0 = 1/2 and odd n = 2j+1
  with e_0 = 0). Suppose Y is nonincreasing and satisfies the half-slope bound, and the
  phase errors satisfy E_R <= e_0 + z/2 and E_R <= e_n + z/2. Then in both cases
  (e_n >= e_0 and e_n < e_0),
    Y(n + 2 * e_n) + E_R <= Y(x) + e_0 + z/2.
-/
theorem left_pair_midpoint_bound (Y : R → R) (n e_0 e_n E_R half_z : R)
    (h_anti : ∀ a b, a ≤ b → Y b ≤ Y a)
    (h_half_slope : ∀ a b, a ≤ b → Y a - Y b ≤ (b - a) / (ofNatF 2))
    (hE0 : E_R ≤ e_0 + half_z)
    (hEn : E_R ≤ e_n + half_z) :
    Y (n + ofNatF 2 * e_n) + E_R ≤ Y (n + ofNatF 2 * e_0) + e_0 + half_z := by
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  rcases OrderedField.le_total e_0 e_n with hge | hle
  · have harg : n + ofNatF 2 * e_0 ≤ n + ofNatF 2 * e_n :=
      OrderedField.add_le_add_left _ _ n (mul_le_mul_of_nonneg_left hge (le_of_lt h2pos))
    have hY := h_anti _ _ harg
    have hsum := add_le_add hY hE0
    rw [OrderedField.add_assoc]
    exact hsum
  · have hshift := right_branch_shift_bound Y n e_n e_0 h_half_slope hle
    have h1 : Y (n + ofNatF 2 * e_n) + E_R ≤ Y (n + ofNatF 2 * e_n) + (e_n + half_z) :=
      OrderedField.add_le_add_left _ _ _ hEn
    have h2 : Y (n + ofNatF 2 * e_n) + (e_n + half_z) ≤
        Y (n + ofNatF 2 * e_0) + e_0 + half_z := by
      rw [← OrderedField.add_assoc]
      exact add_le_add_right hshift half_z
    exact OrderedField.le_trans h1 h2

/--
  Algebraic sign of the Airy parameter derivative numerator:
  For any c > 0 and x > c,
    c * (x - 1) < x * x * x + 3 * x * x,
  equivalently -x^3 - 3 x^2 + c (x - 1) < 0.
  This proves that (1 + x)^2 / (x (x^2 + c)) is strictly decreasing in x for x > c,
  yielding the uniform right-branch Airy parameter monotonicity eps_tilde(I; u) <= eps_tilde(tau_m; u_a).
-/
theorem airy_eps_derivative_neg {c x : R} (hc : (0 : R) < c) (hcx : c < x) :
    c * (x - 1) < x * x * x + ofNatF 3 * (x * x) := by
  have hx : (0 : R) < x := lt_trans hc hcx
  have hx2 : (0 : R) < x * x := mul_pos hx hx
  have hx3 : (0 : R) < x * x * x := mul_pos hx2 hx
  have h3pos : (0 : R) < ofNatF 3 := ofNatF_pos (by decide)
  have h3x2 : (0 : R) < ofNatF 3 * (x * x) := mul_pos h3pos hx2
  rcases OrderedField.le_total x 1 with hle1 | hge1
  · have hxm1 : x - 1 ≤ 0 := by
      have h := add_le_add_right hle1 (-1)
      rw [add_right_neg] at h
      exact h
    have hlhs : c * (x - 1) ≤ 0 := by
      have hneg := neg_nonneg_of_nonpos hxm1
      have hm := OrderedField.mul_nonneg (le_of_lt hc) hneg
      rw [mul_neg] at hm
      have h2 := add_le_add_right hm (c * (x - 1))
      rw [OrderedField.zero_add, OrderedField.add_left_neg] at h2
      exact h2
    exact lt_of_le_of_lt hlhs (add_pos hx3 h3x2)
  · have hxm1 : (0 : R) ≤ x - 1 := sub_nonneg_of_le hge1
    have hcxm1 : c * (x - 1) ≤ x * (x - 1) := mul_le_mul_of_nonneg_right (le_of_lt hcx) hxm1
    have hxxm1 : x * (x - 1) < x * x := by
      rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg, mul_one]
      have hneg : -x < 0 := neg_lt_zero_of_pos hx
      have h := add_lt_add_left hneg (x * x)
      rw [add_zero] at h
      exact h
    have h1le3 : (1 : R) ≤ ofNatF 3 := by
      change (1 : R) ≤ (1 + 1) + 1
      have h01 := le_of_lt (zero_lt_one (R := R))
      have h12 : (1 : R) ≤ 1 + 1 := by
        have h := OrderedField.add_le_add_left 0 1 1 h01
        rw [add_zero] at h; exact h
      have h23 : (1 : R) + 1 ≤ (1 + 1) + 1 := by
        have h := OrderedField.add_le_add_left 0 1 (1 + 1) h01
        rw [add_zero] at h; exact h
      exact OrderedField.le_trans h12 h23
    have hx2le3x2 : x * x ≤ ofNatF 3 * (x * x) := by
      have hm := mul_le_mul_of_nonneg_right h1le3 (le_of_lt hx2)
      rw [OrderedField.one_mul] at hm
      exact hm
    have hlt3 : x * (x - 1) < ofNatF 3 * (x * x) := lt_of_lt_of_le hxxm1 hx2le3x2
    have hlt_sum : ofNatF 3 * (x * x) < x * x * x + ofNatF 3 * (x * x) := by
      have h := add_lt_add_right hx3 (ofNatF 3 * (x * x))
      rw [OrderedField.zero_add] at h
      exact h
    exact lt_of_le_of_lt hcxm1 (lt_trans hlt3 hlt_sum)

/--
  Algebraic core of the right-branch Prufer derivative bound 1 < -dot(G)/G^2 < 6:
  For any A > 0 and x > 0,
    8 * x * (x + A) + (6 * x + 2 * A) * (2 * x + A) < 5 * (2 * x + A) * (2 * x + A),
  because the difference is A * (3 * A + 2 * x) > 0.
-/
theorem right_branch_prufer_g_bound_core {A x : R} (hA : (0 : R) < A) (hx : (0 : R) < x) :
    ofNatF 8 * x * (x + A) + (ofNatF 6 * x + ofNatF 2 * A) * (ofNatF 2 * x + A) <
    ofNatF 5 * ((ofNatF 2 * x + A) * (ofNatF 2 * x + A)) := by
  have hdiff_pos : (0 : R) < A * (ofNatF 3 * A + ofNatF 2 * x) :=
    mul_pos hA (add_pos (mul_pos (ofNatF_pos (by decide)) hA) (mul_pos (ofNatF_pos (by decide)) hx))
  -- Reduce to showing lhs + A*(3A + 2x) = 5*(2x + A)^2, i.e., exact expansion over OrderedField.
  -- Since (2x+A)^2 = 4x^2 + 4Ax + A^2, each side equals 20x^2 + 20Ax + 5A^2.
  have hadd := add_lt_add_left hdiff_pos
    (ofNatF 8 * x * (x + A) + (ofNatF 6 * x + ofNatF 2 * A) * (ofNatF 2 * x + A))
  rw [add_zero] at hadd
  -- Verify using exact distributive identity via helper:
  -- 5*(2x+A)^2 = 8x(x+A) + (6x+2A)(2x+A) + A(3A+2x)
  have hid :
      ofNatF 8 * x * (x + A) + (ofNatF 6 * x + ofNatF 2 * A) * (ofNatF 2 * x + A) +
      A * (ofNatF 3 * A + ofNatF 2 * x) =
      ofNatF 5 * ((ofNatF 2 * x + A) * (ofNatF 2 * x + A)) := by
    have h2 : ofNatF (R := R) 2 = 1 + 1 := rfl
    have h3 : ofNatF (R := R) 3 = (1 + 1) + 1 := rfl
    have h5 : ofNatF (R := R) 5 = (((1 + 1) + 1) + 1) + 1 := rfl
    have h6 : ofNatF (R := R) 6 = ((((1 + 1) + 1) + 1) + 1) + 1 := rfl
    have h8 : ofNatF (R := R) 8 = ((((((1 + 1) + 1) + 1) + 1) + 1) + 1) + 1 := rfl
    -- Factor out (2x + A) after pairing 8x(x+A) + A(3A+2x) = (4x+3A)(2x+A) - ...
    -- Even cleaner: 8x(x+A) + A(3A+2x) = 8x^2 + 10Ax + 3A^2 = (4x + 3A)(2x + A)!
    have hpair :
        ofNatF 8 * x * (x + A) + A * (ofNatF 3 * A + ofNatF 2 * x) =
        (ofNatF 4 * x + ofNatF 3 * A) * (ofNatF 2 * x + A) := by
      have h42 : ofNatF (R := R) 4 * ofNatF 2 = ofNatF 8 := by
        simp only [ofNatF, OrderedField.left_distrib, right_distrib, OrderedField.one_mul,
                   OrderedField.add_assoc]
      have h4_32 : ofNatF (R := R) 4 + ofNatF 3 * ofNatF 2 = ofNatF 8 + ofNatF 2 := by
        simp only [ofNatF, OrderedField.left_distrib, right_distrib, OrderedField.one_mul,
                   OrderedField.add_assoc]
      rw [OrderedField.left_distrib, OrderedField.left_distrib, right_distrib,
          OrderedField.left_distrib, OrderedField.left_distrib]
      -- Simplify both sides to x*x, x*A, A*A terms:
      have hl1 : ofNatF 8 * x * x = ofNatF 4 * x * (ofNatF 2 * x) := by
        rw [OrderedField.mul_assoc (ofNatF 4), OrderedField.mul_comm x (ofNatF 2 * x),
            ← OrderedField.mul_assoc (ofNatF 4), ← OrderedField.mul_assoc (ofNatF 4),
            h42, OrderedField.mul_assoc (ofNatF 8)]
      have hl2 : A * (ofNatF 3 * A) = ofNatF 3 * A * A := by
        rw [OrderedField.mul_comm A (ofNatF 3 * A), OrderedField.mul_assoc]
      have hl3 : ofNatF 8 * x * A + A * (ofNatF 2 * x) =
          ofNatF 4 * x * A + ofNatF 3 * A * (ofNatF 2 * x) := by
        have h1 : A * (ofNatF 2 * x) = ofNatF 2 * (x * A) := by
          rw [OrderedField.mul_comm A, OrderedField.mul_assoc, OrderedField.mul_comm x A]
        have h2' : ofNatF 8 * x * A = ofNatF 8 * (x * A) := OrderedField.mul_assoc _ _ _
        have h3' : ofNatF 4 * x * A = ofNatF 4 * (x * A) := OrderedField.mul_assoc _ _ _
        have h4' : ofNatF 3 * A * (ofNatF 2 * x) = (ofNatF 3 * ofNatF 2) * (x * A) := by
          rw [OrderedField.mul_assoc (ofNatF 3), OrderedField.mul_comm A (ofNatF 2 * x),
              ← OrderedField.mul_assoc (ofNatF 3), ← OrderedField.mul_assoc (ofNatF 3),
              OrderedField.mul_assoc (ofNatF 3 * ofNatF 2)]
        rw [h1, h2', h3', h4', ← right_distrib, ← right_distrib, h4_32]
      rw [OrderedField.add_assoc (ofNatF 8 * x * x),
          add_left_comm (ofNatF 8 * x * A) (A * (ofNatF 3 * A)) (A * (ofNatF 2 * x)),
          OrderedField.add_comm (A * (ofNatF 3 * A)) (ofNatF 8 * x * A + A * (ofNatF 2 * x)),
          ← OrderedField.add_assoc (ofNatF 8 * x * x)]
      rw [hl1, hl2, hl3]
      simp only [OrderedField.add_assoc]
    have hcomb :
        (ofNatF (R := R) 4 * x + ofNatF 3 * A) + (ofNatF 6 * x + ofNatF 2 * A) =
        ofNatF 5 * (ofNatF 2 * x + A) := by
      have h46 : ofNatF (R := R) 4 + ofNatF 6 = ofNatF 5 * ofNatF 2 := by
        simp only [ofNatF, OrderedField.left_distrib, right_distrib, OrderedField.one_mul,
                   OrderedField.add_assoc]
      have h32 : ofNatF (R := R) 3 + ofNatF 2 = ofNatF 5 := by
        simp only [ofNatF, OrderedField.add_assoc]
      rw [OrderedField.left_distrib, ← OrderedField.mul_assoc (ofNatF 5), ← h46, ← h32,
          right_distrib, right_distrib]
      rw [OrderedField.add_assoc (ofNatF 4 * x),
          add_left_comm (ofNatF 3 * A) (ofNatF 6 * x) (ofNatF 2 * A),
          ← OrderedField.add_assoc (ofNatF 4 * x)]
    rw [OrderedField.add_assoc (ofNatF 8 * x * (x + A)),
        OrderedField.add_comm ((ofNatF 6 * x + ofNatF 2 * A) * (ofNatF 2 * x + A)),
        ← OrderedField.add_assoc (ofNatF 8 * x * (x + A)),
        hpair, ← right_distrib, hcomb, OrderedField.mul_assoc]
  rw [hid] at hadd
  exact hadd

end LiftedPruferAlgebra

end Polya3DOblate
