/-
Copyright (c) 2026 zsc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: zsc
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

/-!
# Integer representations of finite affine ceiling sequences

An affine ceiling sequence has the form `sequence t b i = ⌈i * t - b⌉`.
We study integer parameters `T, B` representing its first `n` terms as
`⌈(i * T - B) / K⌉`, with a positive integer denominator `K` independent of `t, b`.

## Main definitions

* `AffineCeil.sequence`: an affine ceiling sequence.
* `AffineCeil.Represents`: integer parameters representing a finite sequence.
* `AffineCeil.IsUniversalDenominator`: a positive denominator that represents every
  affine ceiling sequence of a given length.

## Main results

* `AffineCeil.represents_iff`: the integer inequalities characterizing a representation.
* `AffineCeil.exists_represents_iff`: eliminate the intercept using pairwise slope constraints.

This is the finite ceiling-sequence problem arising from exact affine quantization in
[Lin et al.][LinSunXieZhouZhang2020], §3. As in the paper's definition of `Kₙ`, the
integer slope may be zero. The equivalence with a division-based quantizer requires a
nonzero slope; the paper discusses that additional condition in Appendix E.

## References

* [Lin et al., *Optimal Quantization for Batch Normalization in Neural Network Deployments
  and Beyond*][LinSunXieZhouZhang2020]

## Tags

ceiling, affine sequence, rational representation, Diophantine approximation, quantization
-/

@[expose] public section

namespace AffineCeil

/-- An affine ceiling sequence. -/
noncomputable def sequence (t b : ℝ) (i : ℤ) : ℤ := ⌈(i : ℝ) * t - b⌉

/-- Integer parameters with shared denominator `K` represent the first `n` terms. -/
def Represents (n K : ℕ) (S : ℤ → ℤ) (T B : ℤ) : Prop :=
  ∀ i : ℤ, 1 ≤ i → i ≤ n → ⌈((i * T - B : ℤ) : ℝ) / (K : ℝ)⌉ = S i

/-- A positive shared denominator represents every affine ceiling sequence of length `n`.
The slope `T` is allowed to be zero. -/
def IsUniversalDenominator (n K : ℕ) : Prop :=
  0 < K ∧ ∀ t b : ℝ, ∃ T B : ℤ, Represents n K (sequence t b) T B

/-- Ceiling representation is equivalent to a family of strict and weak integer bounds. -/
theorem represents_iff {n K : ℕ} (hK : 0 < K) {S : ℤ → ℤ} {T B : ℤ} :
    Represents n K S T B ↔
      ∀ i : ℤ, 1 ≤ i → i ≤ n →
        (K : ℤ) * (S i - 1) < i * T - B ∧ i * T - B ≤ (K : ℤ) * S i := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  unfold Represents
  congr! 3
  rw [Int.ceil_eq_iff, lt_div_iff₀ hKR, div_le_iff₀ hKR]
  norm_cast
  simp only [mul_comm]

/-- Rounding an affine sequence upwards has nonnegative error. -/
theorem sequence_sub_nonneg (t b : ℝ) (i : ℤ) :
    0 ≤ (sequence t b i : ℝ) - ((i : ℝ) * t - b) :=
  sub_nonneg.mpr (Int.le_ceil _)

/-- Rounding an affine sequence upwards has error strictly less than one. -/
theorem sequence_sub_lt_one (t b : ℝ) (i : ℤ) :
    (sequence t b i : ℝ) - ((i : ℝ) * t - b) < 1 := by
  rw [sub_lt_iff_lt_add, add_comm]
  exact Int.ceil_lt_add_one _

/-- Every pair of represented terms gives a strict lower constraint on the slope. -/
theorem Represents.lt_slope {n K : ℕ} (hK : 0 < K) {S : ℤ → ℤ} {T B : ℤ}
    (h : Represents n K S T B) {i j : ℤ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (K : ℤ) * (S i - S j - 1) < (i - j) * T := by
  have hi' := (represents_iff hK).mp h i hi hin
  have hj' := (represents_iff hK).mp h j hj hjn
  nlinarith

/-- Every pair of represented terms gives a strict upper constraint on the slope. -/
theorem Represents.slope_lt {n K : ℕ} (hK : 0 < K) {S : ℤ → ℤ} {T B : ℤ}
    (h : Represents n K S T B) {i j : ℤ}
    (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    (i - j) * T < (K : ℤ) * (S i - S j + 1) := by
  have hi' := (represents_iff hK).mp h i hi hin
  have hj' := (represents_iff hK).mp h j hj hjn
  nlinarith

/-- Pairwise slope constraints suffice to choose an integer intercept. -/
theorem exists_represents_of_slope_bounds {n K : ℕ} (hK : 0 < K)
    {S : ℤ → ℤ} {T : ℤ}
    (hT : ∀ i j : ℤ, 1 ≤ j → j < i → i ≤ n →
      (K : ℤ) * (S i - S j - 1) < (i - j) * T ∧
        (i - j) * T < (K : ℤ) * (S i - S j + 1)) :
    ∃ B : ℤ, Represents n K S T B := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, fun i hi hin ↦ by omega⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn
  let indices : Finset ℤ := Finset.Icc 1 n
  have hnonempty : indices.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hn⟩⟩
  obtain ⟨j, hj, hmax⟩ := indices.exists_max_image (fun i ↦ i * T - K * S i) hnonempty
  have hjb : 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
  refine ⟨j * T - K * S j, (represents_iff hK).mpr ?_⟩
  intro i hi hin
  have hle := hmax i (Finset.mem_Icc.mpr ⟨hi, hin⟩)
  have hlt : j * T - K * S j < i * T - K * S i + K := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hT j i hi hij hjb.2
      nlinarith
    · have : (0 : ℤ) < K := by exact_mod_cast hK
      omega
    · have := hT i j hjb.1 hji hin
      nlinarith
  constructor <;> nlinarith

/-- An integer intercept exists exactly when all pairwise slope constraints hold. -/
theorem exists_represents_iff {n K : ℕ} (hK : 0 < K) {S : ℤ → ℤ} {T : ℤ} :
    (∃ B : ℤ, Represents n K S T B) ↔
      ∀ i j : ℤ, 1 ≤ j → j < i → i ≤ n →
        (K : ℤ) * (S i - S j - 1) < (i - j) * T ∧
          (i - j) * T < (K : ℤ) * (S i - S j + 1) := by
  refine ⟨?_, exists_represents_of_slope_bounds hK⟩
  rintro ⟨B, hB⟩ i j hj hji hin
  exact ⟨hB.lt_slope hK (by omega) hin hj (by omega),
    hB.slope_lt hK (by omega) hin hj (by omega)⟩

/-- Adding an integer to the real slope adds the corresponding integer linear sequence. -/
theorem sequence_add_int_slope (t b : ℝ) (z i : ℤ) :
    sequence (t + z) b i = sequence t b i + i * z := by
  unfold sequence
  have heq : (i : ℝ) * (t + z) - b = (i * t - b) + (i * z : ℤ) := by
    push_cast
    ring
  rw [heq, Int.ceil_add_intCast]

/-- Restricting the sequence length preserves the universal-denominator property. -/
theorem IsUniversalDenominator.mono_length {m n K : ℕ}
    (h : IsUniversalDenominator n K) (hmn : m ≤ n) :
    IsUniversalDenominator m K := by
  refine ⟨h.1, fun t b ↦ ?_⟩
  obtain ⟨T, B, hTB⟩ := h.2 t b
  exact ⟨T, B, fun i hi him ↦ hTB i hi (by omega)⟩

end AffineCeil
