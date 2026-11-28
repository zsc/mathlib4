/-
Copyright (c) 2026 zsc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: zsc
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.NumberTheory.DiophantineApproximation.AffineCeil.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Uniform denominator bounds for affine ceiling sequences

The denominator bounds in Propositions 2 and 3 of
[Lin et al.][LinSunXieZhouZhang2020]. The least positive universal denominator is
`leastDenominator n`, denoted by `Kₙ` in the paper.

* `isUniversalDenominator_of_lt`: for `n ≥ 5`, every integer denominator
  `K > (n - 1)(n - 3) / 2` represents every affine ceiling sequence.
* `exists_isUniversalDenominator`: such a denominator exists for every finite length.
* `leastDenominator_upper_bound`: `Kₙ ≤ ⌊(n - 1)(n - 3) / 2⌋ + 1` for `n ≥ 5`.
* `leastDenominator_lower_bound`: `Kₙ ≥ (n - 1)² / 4` for `n ≥ 15`.
* `leastDenominator_strict_lower_bound`: `Kₙ > n² / 4` for `n ≥ 27`.

The lower bounds are also provided for every universal denominator individually.

The upper bound follows by eliminating the integer intercept and bounding the
gap between all lower and upper slope constraints. When the cross determinant
is one, the two index intervals must be disjoint. The proof below shows this
directly by an integer change of coordinates, avoiding fractional-part cases.

For the lower bound, three affine sequences force three integer slopes into
overlapping open intervals. Integrality then bounds the first slope and hence
the shared denominator. This also supplies the last case analysis left implicit
in the paper's proof of the strict lower bound.
-/

public section

namespace AffineCeil

private theorem sequence_error (t b : ℝ) (i : ℤ) :
    0 ≤ (sequence t b i : ℝ) - ((i : ℝ) * t - b) ∧
      (sequence t b i : ℝ) - ((i : ℝ) * t - b) < 1 :=
  ⟨sequence_sub_nonneg t b i, sequence_sub_lt_one t b i⟩

-- A determinant-one change of coordinates cannot place an integer point
-- strictly between the two adjacent boundary levels in overlapping intervals.
private theorem separated_of_det_one {a c p q r s : ℤ} {t : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hdet : a * q - c * p = 1)
    (hp : (p : ℝ) < a * t) (hq : (c : ℝ) * t < q)
    (hlo : 1 - ((q : ℝ) - c * t) - ((a : ℝ) * t - p) < (s : ℝ) - r * t)
    (hhi : (s : ℝ) - r * t < 1) : r ≤ -c ∨ a ≤ r := by
  by_contra h
  push Not at h
  let A := a * s - p * r
  let C := c * s - q * r
  have hid : c * A - a * C = r := by
    dsimp [A, C]
    linear_combination r * hdet
  have hcases : (A < a ∧ C < c) ∨ (a ≤ A ∧ c ≤ C) := by
    by_cases hA : A < a
    · left
      refine ⟨hA, ?_⟩
      by_contra hC
      have : c ≤ C := by omega
      nlinarith
    · right
      refine ⟨by omega, ?_⟩
      by_contra hC
      have : C < c := by omega
      nlinarith
  let u : ℝ := q - c * t
  let v : ℝ := a * t - p
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hdetR : (a : ℝ) * q - c * p = 1 := by exact_mod_cast hdet
  have hunit : u * a + v * c = 1 := by dsimp [u, v]; nlinarith [hdetR]
  have hweighted : u * A + v * C = (s : ℝ) - r * t := by
    dsimp [u, v, A, C]
    push_cast
    linear_combination ((s : ℝ) - r * t) * hdetR
  rcases hcases with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · have hAR : (A : ℝ) ≤ (a : ℝ) - 1 := by exact_mod_cast (show A ≤ a - 1 by omega)
    have hCR : (C : ℝ) ≤ (c : ℝ) - 1 := by exact_mod_cast (show C ≤ c - 1 by omega)
    have hAu := mul_le_mul_of_nonneg_left hAR hu.le
    have hCv := mul_le_mul_of_nonneg_left hCR hv.le
    change 1 - u - v < (s : ℝ) - r * t at hlo
    nlinarith
  · have hAR : (a : ℝ) ≤ A := by exact_mod_cast hA
    have hCR : (c : ℝ) ≤ C := by exact_mod_cast hC
    have hAu := mul_le_mul_of_nonneg_left hAR hu.le
    have hCv := mul_le_mul_of_nonneg_left hCR hv.le
    nlinarith

private theorem sequence_mono_lipschitz {t b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {i j : ℤ} (hij : i ≤ j) :
    0 ≤ sequence t b j - sequence t b i ∧
      sequence t b j - sequence t b i ≤ j - i := by
  have hi := sequence_error t b i
  have hj := sequence_error t b j
  have hijR : (0 : ℝ) ≤ (j : ℝ) - i := by exact_mod_cast (sub_nonneg.mpr hij)
  have hm := mul_nonneg hijR ht
  have hl := mul_le_of_le_one_right hijR ht'
  have hlow : (-1 : ℤ) < sequence t b j - sequence t b i := by
    have : (-1 : ℝ) < (sequence t b j : ℝ) - sequence t b i := by linarith
    exact_mod_cast this
  have hupp : sequence t b j - sequence t b i < j - i + 1 := by
    have : (sequence t b j : ℝ) - sequence t b i < (j : ℝ) - i + 1 := by
      nlinarith
    exact_mod_cast this
  omega

private theorem sequence_cross_gap {n i j l m : ℤ} {t b : ℝ}
    (hn : 5 ≤ n) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hj : 1 ≤ j) (hji : j < i) (hin : i ≤ n)
    (hm : 1 ≤ m) (hml : m < l) (hln : l ≤ n) :
    2 * (i - j) * (l - m) ≤ (n - 1) * (n - 3) *
      ((i - j) * (sequence t b l - sequence t b m + 1) -
        (l - m) * (sequence t b i - sequence t b j - 1)) := by
  let a := i - j
  let c := l - m
  let p := sequence t b i - sequence t b j - 1
  let q := sequence t b l - sequence t b m + 1
  let D := a * q - c * p
  have ha : 0 < a := by dsimp [a]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have han : a ≤ n - 1 := by dsimp [a]; omega
  have hcn : c ≤ n - 1 := by dsimp [c]; omega
  have hi := sequence_error t b i
  have hj' := sequence_error t b j
  have hl := sequence_error t b l
  have hm' := sequence_error t b m
  have hp : (p : ℝ) < a * t := by dsimp [p, a]; push_cast; linarith
  have hq : (c : ℝ) * t < q := by dsimp [q, c]; push_cast; linarith
  have hD : 0 < D := by
    have h₁ := mul_lt_mul_of_pos_left hp (show (0 : ℝ) < c by exact_mod_cast hc)
    have h₂ := mul_lt_mul_of_pos_left hq (show (0 : ℝ) < a by exact_mod_cast ha)
    have : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; nlinarith
    exact_mod_cast this
  have hprod : 0 ≤ (n - 1) * (n - 3) := mul_nonneg (by omega) (by omega)
  change 2 * a * c ≤ (n - 1) * (n - 3) * D
  by_cases hac : a = c
  · have hqp : 1 ≤ q - p := by
      rw [hac] at hp
      have hpq : p < q := by exact_mod_cast (lt_trans hp hq)
      omega
    have hDa : a ≤ D := by
      have := mul_le_mul_of_nonneg_left hqp ha.le
      dsimp [D]
      rw [← hac]
      nlinarith
    have hbase : 2 * a ≤ (n - 1) * (n - 3) := by
      nlinarith [mul_nonneg (show 0 ≤ n - 1 by omega) (show 0 ≤ n - 5 by omega)]
    have h₁ := mul_le_mul_of_nonneg_left hbase ha.le
    have h₂ := mul_le_mul_of_nonneg_left hDa hprod
    rw [← hac]
    nlinarith
  by_cases hD1 : D = 1
  · have hsep : m - j ≤ -c ∨ a ≤ m - j := by
      apply separated_of_det_one (s := sequence t b m - sequence t b j)
        ha hc hD1 hp hq
      · dsimp [q, c, a, p]
        push_cast
        linarith
      · push_cast
        linarith
    have hsum : a + c ≤ n - 1 := by dsimp [a, c] at *; omega
    nlinarith [sq_nonneg (a - c),
      mul_nonneg (show 0 ≤ n - 1 - (a + c) by omega)
        (show 0 ≤ n - 1 + (a + c) by omega),
      mul_nonneg (show 0 ≤ n - 1 by omega) (show 0 ≤ n - 5 by omega)]
  by_cases hD2 : D = 2
  · have hnot : ¬(a = n - 1 ∧ c = n - 2) := by
      rintro ⟨ha', hc'⟩
      have hieq : i = n := by dsimp [a] at ha'; omega
      have hjeq : j = 1 := by dsimp [a] at ha'; omega
      have h₁ := sequence_mono_lipschitz (b := b) ht ht' (show j ≤ m by omega)
      have h₂ := sequence_mono_lipschitz (b := b) ht ht' (show l ≤ i by omega)
      have h₃ := sequence_mono_lipschitz (b := b) ht ht' hji.le
      have hqp : p + 1 ≤ q := by dsimp [p, q, a, c] at *; omega
      have hp0 : -1 ≤ p := by dsimp [p]; omega
      have hmul := mul_le_mul_of_nonneg_left hqp (show 0 ≤ n - 1 by omega)
      dsimp [D] at hD2
      rw [ha', hc'] at hD2
      nlinarith
    have hnot' : ¬(a = n - 2 ∧ c = n - 1) := by
      rintro ⟨ha', hc'⟩
      have hleq : l = n := by dsimp [c] at hc'; omega
      have hmeq : m = 1 := by dsimp [c] at hc'; omega
      have h₁ := sequence_mono_lipschitz (b := b) ht ht' (show m ≤ j by omega)
      have h₂ := sequence_mono_lipschitz (b := b) ht ht' (show i ≤ l by omega)
      have h₃ := sequence_mono_lipschitz (b := b) ht ht' hji.le
      have hqp : p + 2 ≤ q := by dsimp [p, q]; omega
      have hpa : p ≤ n - 3 := by dsimp [p, a] at *; omega
      have hmul := mul_le_mul_of_nonneg_left hqp (show 0 ≤ n - 2 by omega)
      dsimp [D] at hD2
      rw [ha', hc'] at hD2
      nlinarith
    have hsmall : a ≤ n - 3 ∨ c ≤ n - 3 := by omega
    have hbound : a * c ≤ (n - 1) * (n - 3) := by
      rcases hsmall with hsmall | hsmall
      · nlinarith [mul_nonneg (show 0 ≤ n - 3 - a by omega) hc.le,
          mul_nonneg (show 0 ≤ n - 1 - c by omega) (show 0 ≤ n - 3 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ n - 3 - c by omega) ha.le,
          mul_nonneg (show 0 ≤ n - 1 - a by omega) (show 0 ≤ n - 3 by omega)]
    nlinarith
  · have hD3 : 3 ≤ D := by omega
    have hsmall : a ≤ n - 2 ∨ c ≤ n - 2 := by omega
    have hbound : a * c ≤ (n - 1) * (n - 2) := by
      rcases hsmall with hsmall | hsmall
      · nlinarith [mul_nonneg (show 0 ≤ n - 2 - a by omega) hc.le,
          mul_nonneg (show 0 ≤ n - 1 - c by omega) (show 0 ≤ n - 2 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ n - 2 - c by omega) ha.le,
          mul_nonneg (show 0 ≤ n - 1 - a by omega) (show 0 ≤ n - 2 by omega)]
    have hmul := mul_le_mul_of_nonneg_left hD3 hprod
    nlinarith [mul_nonneg (show 0 ≤ n - 1 by omega) (show 0 ≤ n - 5 by omega)]

private theorem scaled_slope_gap {n K : ℕ} {i j l m : ℤ} {t b : ℝ}
    (hn : 5 ≤ n) (hK : ((n : ℝ) - 1) * ((n : ℝ) - 3) < 2 * K)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hj : 1 ≤ j) (hji : j < i) (hin : i ≤ n)
    (hm : 1 ≤ m) (hml : m < l) (hln : l ≤ n) :
    (K : ℝ) * (sequence t b i - sequence t b j - 1 : ℤ) / (i - j : ℤ) + 1 <
      (K : ℝ) * (sequence t b l - sequence t b m + 1 : ℤ) / (l - m : ℤ) := by
  let a := i - j
  let c := l - m
  let p := sequence t b i - sequence t b j - 1
  let q := sequence t b l - sequence t b m + 1
  let D := a * q - c * p
  have hnZ : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; omega
  have hc : 0 < c := by dsimp [c]; omega
  have hcross := sequence_cross_gap (b := b) hnZ ht ht' hj hji hin hm hml hln
  change 2 * a * c ≤ ((n : ℤ) - 1) * ((n : ℤ) - 3) * D at hcross
  have hprod : 0 < ((n : ℤ) - 1) * ((n : ℤ) - 3) := mul_pos (by omega) (by omega)
  have hD : 0 < D := by nlinarith [mul_pos ha hc]
  have hKZ : ((n : ℤ) - 1) * ((n : ℤ) - 3) < 2 * K := by exact_mod_cast hK
  have hmul := mul_lt_mul_of_pos_right hKZ hD
  have hstrict : a * c < (K : ℤ) * D := by nlinarith
  have hstrictR : (a : ℝ) * c < K * ((a : ℝ) * q - c * p) := by
    exact_mod_cast hstrict
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  change (K : ℝ) * p / a + 1 < (K : ℝ) * q / c
  apply (lt_div_iff₀ hcR).mpr
  have heq : ((K : ℝ) * p / a + 1) * c = ((K : ℝ) * p * c + a * c) / a := by
    field_simp [ne_of_gt haR]
  rw [heq, div_lt_iff₀ haR]
  nlinarith

private theorem exists_represents_normalized {n K : ℕ} {t b : ℝ}
    (hn : 5 ≤ n) (hK : ((n : ℝ) - 1) * ((n : ℝ) - 3) < 2 * K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ T B : ℤ, Represents n K (sequence t b) T B := by
  classical
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hKpos : 0 < K := by
    have hprod : (0 : ℝ) ≤ (n - 1) * (n - 3) :=
      mul_nonneg (by linarith) (by linarith)
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  let indices : Finset ℤ := Finset.Icc 1 n
  let pairs := (indices ×ˢ indices).filter (fun ij ↦ ij.2 < ij.1)
  have mem_pairs (ij : ℤ × ℤ) : ij ∈ pairs ↔ 1 ≤ ij.2 ∧ ij.2 < ij.1 ∧ ij.1 ≤ n := by
    simp only [pairs, indices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have hnonempty : pairs.Nonempty := ⟨(2, 1), (mem_pairs _).mpr (by omega)⟩
  let lower (ij : ℤ × ℤ) : ℝ :=
    K * (sequence t b ij.1 - sequence t b ij.2 - 1 : ℤ) / (ij.1 - ij.2 : ℤ)
  obtain ⟨ij, hij, hmax⟩ := pairs.exists_max_image lower hnonempty
  obtain ⟨hj, hji, hin⟩ := (mem_pairs ij).mp hij
  let T : ℤ := ⌊lower ij⌋ + 1
  have hTlow : lower ij < (T : ℝ) := by
    simpa only [T, Int.cast_add, Int.cast_one] using Int.lt_floor_add_one (lower ij)
  have hTupp : (T : ℝ) ≤ lower ij + 1 := by
    have := Int.floor_le (lower ij)
    dsimp [T]
    push_cast
    linarith
  refine ⟨T, exists_represents_of_slope_bounds hKpos ?_⟩
  intro i j hj' hji' hin'
  have hlow : lower (i, j) < (T : ℝ) :=
    lt_of_le_of_lt (hmax (i, j) ((mem_pairs _).mpr ⟨hj', hji', hin'⟩)) hTlow
  have hupper := scaled_slope_gap (b := b) hn hK ht ht' hj hji hin hj' hji' hin'
  change lower ij + 1 < (K : ℝ) * (sequence t b i - sequence t b j + 1 : ℤ) /
    (i - j : ℤ) at hupper
  have hupper' := lt_of_le_of_lt hTupp hupper
  have hden : (0 : ℝ) < (i - j : ℤ) := by exact_mod_cast (sub_pos.mpr hji')
  have h₁ := (div_lt_iff₀ hden).mp hlow
  have h₂ := (lt_div_iff₀ hden).mp hupper'
  constructor
  · have : (K : ℝ) * (sequence t b i - sequence t b j - 1 : ℤ) <
        (i - j : ℤ) * (T : ℝ) := by simpa only [mul_comm] using h₁
    exact_mod_cast this
  · have : ((i - j : ℤ) : ℝ) * T <
        (K : ℝ) * (sequence t b i - sequence t b j + 1 : ℤ) := by
      simpa only [mul_comm] using h₂
    exact_mod_cast this

/-- Proposition 2: every integer denominator strictly greater than `(n - 1)(n - 3) / 2`
represents all affine ceiling sequences of length `n`, provided `n ≥ 5`. -/
theorem isUniversalDenominator_of_lt {n K : ℕ} (hn : 5 ≤ n)
    (hK : ((n : ℝ) - 1) * ((n : ℝ) - 3) < 2 * K) : IsUniversalDenominator n K := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hKpos : 0 < K := by
    have hprod : (0 : ℝ) ≤ (n - 1) * (n - 3) :=
      mul_nonneg (by linarith) (by linarith)
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  refine ⟨hKpos, fun t b ↦ ?_⟩
  let z : ℤ := ⌊t⌋
  have ht : 0 ≤ t - z := sub_nonneg.mpr (Int.floor_le t)
  have ht' : t - z ≤ 1 := by
    change t - (⌊t⌋ : ℝ) ≤ 1
    have := Int.lt_floor_add_one t
    linarith
  obtain ⟨T, B, hTB⟩ := exists_represents_normalized (b := b) hn hK ht ht'
  refine ⟨T + K * z, B, ?_⟩
  intro i hi hin
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hKpos)
  have heq : ((i * (T + K * z) - B : ℤ) : ℝ) / K =
      ((i * T - B : ℤ) : ℝ) / K + (i * z : ℤ) := by
    push_cast
    field_simp [hKR]
    ring
  rw [heq, Int.ceil_add_intCast, hTB i hi hin, ← sequence_add_int_slope]
  congr 1
  ring

-- These are the three slope intervals obtained from the paper's explicit
-- sequences with denominators n - 2, n - 3 and n - 4.
private theorem three_slopes_lower_bound {n K x y z : ℤ} (hn : 15 ≤ n)
    (hx : (n - 3) * x < K ∧ K < (n - 1) * x)
    (hy : (n - 4) * y < K ∧ K < (n - 2) * y)
    (hz : (n - 5) * z < K ∧ K < (n - 3) * z) :
    (n - 3) ^ 2 + 3 ≤ 3 * K := by
  have hxpos : 0 < x := by nlinarith
  have hzgt : x < z := by nlinarith
  have hxbound : n - 3 ≤ 3 * x := by
    by_cases hz2 : x + 2 ≤ z
    · have hh : (n - 5) * (x + 2) + 2 ≤ (n - 1) * x := by nlinarith
      nlinarith
    · have hzeq : z = x + 1 := by omega
      by_cases hyx : y ≤ x
      · have hh : (n - 5) * (x + 1) + 2 ≤ (n - 2) * x := by nlinarith
        nlinarith
      · have hyz : x + 1 ≤ y := by omega
        have hh : (n - 4) * (x + 1) + 2 ≤ (n - 1) * x := by nlinarith
        nlinarith
  have hh := mul_le_mul_of_nonneg_left hxbound (show 0 ≤ n - 3 by omega)
  nlinarith

private theorem IsUniversalDenominator.exists_slope {n K : ℕ} (h : IsUniversalDenominator n K)
    {d : ℤ} (hd : 2 ≤ d) (hdn : d + 2 ≤ n) :
    ∃ T : ℤ, (d - 1) * T < K ∧ (K : ℤ) < (d + 1) * T := by
  let t : ℝ := 1 / d
  let b : ℝ := 3 / (2 * d) - 1
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hden : (0 : ℝ) < 2 * d := by linarith
  have hval (i : ℤ) : (i : ℝ) * t - b = (2 * d + 2 * i - 3) / (2 * d) := by
    dsimp [t, b]
    field_simp [hd0]
    ring
  have h₁ : sequence t b 1 = 1 := by
    rw [sequence, hval, Int.ceil_eq_iff, lt_div_iff₀ hden, div_le_iff₀ hden]
    norm_num
    nlinarith
  have h₂ : sequence t b 2 = 2 := by
    rw [sequence, hval, Int.ceil_eq_iff, lt_div_iff₀ hden, div_le_iff₀ hden]
    norm_num
    constructor <;> nlinarith
  have h₃ : sequence t b (d + 1) = 2 := by
    rw [sequence, hval, Int.ceil_eq_iff, lt_div_iff₀ hden, div_le_iff₀ hden]
    push_cast
    constructor <;> nlinarith
  have h₄ : sequence t b (d + 2) = 3 := by
    rw [sequence, hval, Int.ceil_eq_iff, lt_div_iff₀ hden, div_le_iff₀ hden]
    push_cast
    constructor <;> nlinarith
  obtain ⟨T, B, hTB⟩ := h.2 t b
  have hmid := hTB.slope_lt h.1 (i := d + 1) (j := 2)
    (by omega) (by omega) (by omega) (by omega)
  have hfull := hTB.lt_slope h.1 (i := d + 2) (j := 1)
    (by omega) (by omega) (by omega) (by omega)
  rw [h₃, h₂] at hmid
  rw [h₄, h₁] at hfull
  exact ⟨T, by nlinarith [hmid], by nlinarith [hfull]⟩

private theorem IsUniversalDenominator.lower_bound_aux {n K : ℕ} (h : IsUniversalDenominator n K)
    (hn : 15 ≤ n) : ((n : ℤ) - 3) ^ 2 + 3 ≤ 3 * K := by
  have hnZ : (15 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ := h.exists_slope (d := (n : ℤ) - 2) (by omega) (by omega)
  obtain ⟨y, hy⟩ := h.exists_slope (d := (n : ℤ) - 3) (by omega) (by omega)
  obtain ⟨z, hz⟩ := h.exists_slope (d := (n : ℤ) - 4) (by omega) (by omega)
  exact three_slopes_lower_bound (x := x) (y := y) (z := z) hnZ
    (by constructor <;> nlinarith [hx.1, hx.2])
    (by constructor <;> nlinarith [hy.1, hy.2])
    (by constructor <;> nlinarith [hz.1, hz.2])

/-- Proposition 3: every universal denominator is at least `(n - 1)² / 4` for `n ≥ 15`. -/
theorem IsUniversalDenominator.lower_bound {n K : ℕ}
    (h : IsUniversalDenominator n K) (hn : 15 ≤ n) :
    ((n : ℝ) - 1) ^ 2 / 4 ≤ K := by
  have haux : ((n : ℝ) - 3) ^ 2 + 3 ≤ 3 * K := by
    exact_mod_cast h.lower_bound_aux hn
  have hnR : (15 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 3 by linarith)
    (show 0 ≤ (n : ℝ) - 15 by linarith)]

/-- Proposition 3: every universal denominator is strictly greater than `n² / 4` for `n ≥ 27`. -/
theorem IsUniversalDenominator.strict_lower_bound {n K : ℕ} (h : IsUniversalDenominator n K)
    (hn : 27 ≤ n) : (n : ℝ) ^ 2 / 4 < K := by
  have haux : ((n : ℝ) - 3) ^ 2 + 3 ≤ 3 * K := by
    exact_mod_cast h.lower_bound_aux (by omega)
  have hnR : (27 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by linarith)
    (show 0 ≤ (n : ℝ) - 27 by linarith)]

/-- An explicit universal denominator, obtained by rounding the strict upper-bound sequence down
and adding one. -/
theorem isUniversalDenominator_explicit {n : ℕ} (hn : 5 ≤ n) :
    IsUniversalDenominator n ((n - 1) * (n - 3) / 2 + 1) := by
  apply isUniversalDenominator_of_lt hn
  have hnat : (n - 1) * (n - 3) < 2 * ((n - 1) * (n - 3) / 2 + 1) := by omega
  have hcast : (((n - 1) * (n - 3) : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 3) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  rw [← hcast]
  exact_mod_cast hnat

/-- Proposition 2: every finite output range admits a universal denominator. -/
theorem exists_isUniversalDenominator (n : ℕ) : ∃ K : ℕ, IsUniversalDenominator n K := by
  let m := max n 5
  exact ⟨(m - 1) * (m - 3) / 2 + 1,
    (isUniversalDenominator_explicit (le_max_right n 5)).mono_length (le_max_left n 5)⟩

/-- The least positive universal denominator for affine ceiling sequences of length `n`.
This is `Kₙ` in the paper. It permits zero integer slope, as does the paper's analysis. -/
noncomputable def leastDenominator (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_isUniversalDenominator n)

/-- The least universal denominator represents every real affine ceiling sequence. -/
theorem isUniversalDenominator_leastDenominator (n : ℕ) :
    IsUniversalDenominator n (leastDenominator n) := by
  classical
  exact Nat.find_spec (exists_isUniversalDenominator n)

/-- No universal denominator is smaller than the least universal denominator. -/
theorem leastDenominator_le {n K : ℕ} (h : IsUniversalDenominator n K) :
    leastDenominator n ≤ K := by
  classical
  exact Nat.find_min' (exists_isUniversalDenominator n) h

/-- The explicit upper bound in Proposition 2. -/
theorem leastDenominator_upper_bound {n : ℕ} (hn : 5 ≤ n) :
    leastDenominator n ≤ (n - 1) * (n - 3) / 2 + 1 :=
  leastDenominator_le (isUniversalDenominator_explicit hn)

/-- The first lower bound in Proposition 3. -/
theorem leastDenominator_lower_bound {n : ℕ} (hn : 15 ≤ n) :
    ((n : ℝ) - 1) ^ 2 / 4 ≤ leastDenominator n :=
  (isUniversalDenominator_leastDenominator n).lower_bound hn

/-- The strict lower bound in Proposition 3. -/
theorem leastDenominator_strict_lower_bound {n : ℕ} (hn : 27 ≤ n) :
    (n : ℝ) ^ 2 / 4 < leastDenominator n :=
  (isUniversalDenominator_leastDenominator n).strict_lower_bound hn

end AffineCeil
