module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.Combinatorics.DifferenceSet.HyperplaneConstruction
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singer Multiplicative Hyperplane Difference Sets

This module constructs Singer's classical multiplicative hyperplane difference sets in the unit
group `Eˣ` of a finite field extension `E / F` via the kernel of a nonzero `F`-linear functional
`T : E →ₗ[F] F`:

1. **Hyperplane unit subset (`Finset.hyperplaneMulDiffSet`)**:
   - `Finset.hyperplaneMulDiffSet F E T`, the finset of units `x : Eˣ` satisfying `T (x : E) = 0`,
     together with its definitional unfolding `Finset.hyperplaneMulDiffSet_def` and membership lemma
     `Finset.mem_hyperplaneMulDiffSet_iff`.
2. **Cardinality and off-identity difference multiplicities**:
   - `Finset.card_hyperplaneMulDiffSet`: for `[E : F] = n` with `1 ≤ n` and `T ≠ 0`,
     `#(hyperplaneMulDiffSet F E T) = Fintype.card F ^ (n - 1) - 1`.
   - `Finset.mulDiffCount_hyperplaneMulDiffSet`: for `[E : F] = n` with `2 ≤ n`, `T ≠ 0`, and any
     unit `y : Eˣ` outside the image of `F`,
     `mulDiffCount (hyperplaneMulDiffSet F E T) (hyperplaneMulDiffSet F E T) y =`
     `Fintype.card F ^ (n - 2) - 1`.
   - `Finset.mulDiffCount_hyperplaneMulDiffSet_of_card_eq_two`: specialization over a field `F` of
     cardinality `2` for every `y ≠ 1`.
3. **Multiplicative `(2 ^ n - 1, 2 ^ (n - 1) - 1, 2 ^ (n - 2) - 1)`-difference sets**:
   - `Finset.isMulDifferenceSet_hyperplaneMulDiffSet`: when `Fintype.card F = 2`, `[E : F] = n` with
     `3 ≤ n`, and `T ≠ 0`, `hyperplaneMulDiffSet F E T` is a multiplicative
     `(2 ^ n - 1, 2 ^ (n - 1) - 1, 2 ^ (n - 2) - 1)`-difference set in `Eˣ`.
   - `Finset.exists_singerMulDifferenceSet_two_pow` and
     `Finset.exists_singerMulDifferenceSet_galoisField_two`: existence of a multiplicative
     `(2 ^ n - 1, 2 ^ (n - 1) - 1, 2 ^ (n - 2) - 1)`-difference set in `Eˣ` for every finite field
     `E` of order `2 ^ n` with `3 ≤ n` (in particular `GaloisField 2 n`).
   - `Finset.exists_singerMulDifferenceSet_of_card_eight` and
     `Finset.natCard_galoisField_two_three`: concrete `(7, 3, 1)`-difference set witness for
     fields of cardinality `8` such as `GaloisField 2 3`.

## Main declarations

- `Finset.hyperplaneMulDiffSet`, `Finset.hyperplaneMulDiffSet_def`,
  `Finset.mem_hyperplaneMulDiffSet_iff`.
- `Finset.card_hyperplaneMulDiffSet`, `Finset.mulDiffCount_hyperplaneMulDiffSet`,
  `Finset.mulDiffCount_hyperplaneMulDiffSet_of_card_eq_two`.
- `Finset.isMulDifferenceSet_hyperplaneMulDiffSet`,
  `Finset.exists_singerMulDifferenceSet_two_pow`,
  `Finset.exists_singerMulDifferenceSet_galoisField_two`.
- `Finset.exists_singerMulDifferenceSet_of_card_eight`,
  `Finset.natCard_galoisField_two_three`.
-/

public section

namespace Finset

section AuxHelpers

private lemma card_units_mem_submodule {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (W : Submodule F E) [DecidablePred fun x : Eˣ ↦ (x : E) ∈ W] :
    #(univ.filter fun x : Eˣ ↦ (x : E) ∈ W) =
      Fintype.card F ^ Module.finrank F W - 1 := by
  classical
  let _ : Finite W := Subtype.finite
  let _ : Fintype W := Fintype.ofFinite W
  have hW_card : Fintype.card W = Fintype.card F ^ Module.finrank F W := by
    have h := Module.card_eq_pow_finrank (K := F) (V := W)
    simpa only [Nat.card_eq_fintype_card] using h
  have hbij :
      #(univ.filter fun x : Eˣ ↦ (x : E) ∈ W) = #((univ : Finset W).erase 0) := by
    refine Finset.card_bij (fun x hx ↦ ⟨(x : E), (mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro x _
      rw [mem_erase]
      refine ⟨fun h0 ↦ Units.ne_zero x (congrArg Subtype.val h0), mem_univ _⟩
    · intro x₁ _ x₂ _ heq
      exact Units.ext (congrArg Subtype.val heq)
    · intro w hw
      rw [mem_erase] at hw
      have hw0 : (w : E) ≠ 0 := fun h0 ↦ hw.1 (Subtype.ext h0)
      refine ⟨Units.mk0 (w : E) hw0, mem_filter.mpr ⟨mem_univ _, w.2⟩, ?_⟩
      ext
      rfl
  rw [hbij, card_erase_of_mem (mem_univ (0 : W)), card_univ, hW_card]

private lemma finrank_ker_dual_eq_sub_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Module.Finite F E] {n : ℕ} (hn_dim : Module.finrank F E = n)
    {T : E →ₗ[F] F} (hT : T ≠ 0) :
    Module.finrank F (LinearMap.ker T) = n - 1 := by
  have hsurj : Function.Surjective T := by
    have hne : ∃ v : E, T v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hT (LinearMap.ext hall)
    rcases hne with ⟨v₀, hv₀⟩
    intro c
    exact ⟨(c * (T v₀)⁻¹) • v₀, by simp [mul_assoc, inv_mul_cancel₀ hv₀]⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hn_dim] at hnull
  omega

private lemma mulLeft_inv_comp_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {T : E →ₗ[F] F} (hT : T ≠ 0) (y : Eˣ) :
    T.comp (LinearMap.mulLeft F (y⁻¹ : E)) ≠ 0 := by
  intro h0
  apply hT
  ext v
  have hv := DFunLike.congr_fun h0 ((y : E) * v)
  simpa [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc] using hv

private lemma ker_ne_ker_mulLeft_inv {F E : Type*} [Field F] [Field E] [Algebra F E]
    {T : E →ₗ[F] F} (hT : T ≠ 0) {y : Eˣ} (hy : ∀ c : F, (y : E) ≠ algebraMap F E c) :
    LinearMap.ker T ≠ LinearMap.ker (T.comp (LinearMap.mulLeft F (y⁻¹ : E))) := by
  intro hker
  set T₂ : E →ₗ[F] F := T.comp (LinearMap.mulLeft F (y⁻¹ : E))
  have hT₂ : T₂ ≠ 0 := mulLeft_inv_comp_ne_zero hT y
  have hne : ∃ v : E, T v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (LinearMap.ext hall)
  rcases hne with ⟨v₀, hv₀⟩
  set c : F := T₂ v₀ * (T v₀)⁻¹
  have hc_rel : ∀ z : E, T₂ z = c * T z := by
    intro z
    have hmem : z - (T z * (T v₀)⁻¹) • v₀ ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀,
        mul_one, sub_self]
    rw [hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
    dsimp only [c]
    rw [hmem]
    ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hT₂
    ext z
    rw [hc_rel z, hc0, zero_mul, LinearMap.zero_apply]
  have hu_zero : (y⁻¹ : E) - algebraMap F E c = 0 := by
    by_contra hu
    have hv := hc_rel (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀)
    have hleft :
        T₂ (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) -
          c * T (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) = 0 :=
      sub_eq_zero.mpr hv
    have halg :
        c * T (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) =
          T (algebraMap F E c * (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀)) := by
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    have hT₂_val :
        T₂ (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) =
          T ((y⁻¹ : E) * (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀)) := rfl
    have harg :
        (y⁻¹ : E) * (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) -
            algebraMap F E c * (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) =
          v₀ := by
      calc
        (y⁻¹ : E) * (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) -
            algebraMap F E c * (((y⁻¹ : E) - algebraMap F E c)⁻¹ * v₀) =
          (((y⁻¹ : E) - algebraMap F E c) * ((y⁻¹ : E) - algebraMap F E c)⁻¹) * v₀ := by ring
        _ = v₀ := by rw [mul_inv_cancel₀ hu, one_mul]
    rw [hT₂_val, halg, ← map_sub, harg] at hleft
    exact hv₀ hleft
  have hy_inv : (y⁻¹ : E) = algebraMap F E c := sub_eq_zero.mp hu_zero
  apply hy c⁻¹
  calc
    (y : E) = ((y⁻¹ : E))⁻¹ := by simp
    _ = (algebraMap F E c)⁻¹ := by rw [hy_inv]
    _ = algebraMap F E c⁻¹ := (map_inv₀ (algebraMap F E) c).symm

end AuxHelpers

section HyperplaneMulDiffSet

/-- The classical multiplicative Singer hyperplane subset of `Eˣ` cut out by an `F`-linear
functional `T : E →ₗ[F] F`, consisting of all units `x : Eˣ` with `T (x : E) = 0`. -/
@[expose] def hyperplaneMulDiffSet (F : Type*) [Field F] [DecidableEq F]
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (T : E →ₗ[F] F) : Finset Eˣ :=
  univ.filter fun x : Eˣ ↦ T (x : E) = 0

/-- Definitional unfolding of `Finset.hyperplaneMulDiffSet`. -/
lemma hyperplaneMulDiffSet_def (F : Type*) [Field F] [DecidableEq F]
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (T : E →ₗ[F] F) :
    hyperplaneMulDiffSet F E T = univ.filter fun x : Eˣ ↦ T (x : E) = 0 := rfl

@[simp, grind =]
lemma mem_hyperplaneMulDiffSet_iff {F : Type*} [Field F] [DecidableEq F]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {T : E →ₗ[F] F} {x : Eˣ} :
    x ∈ hyperplaneMulDiffSet F E T ↔ T (x : E) = 0 := by
  simp [hyperplaneMulDiffSet_def]

/-- For a nonzero `F`-linear functional `T : E →ₗ[F] F` on an `n`-dimensional finite field
extension `E / F` (`1 ≤ n`), `hyperplaneMulDiffSet F E T` has cardinality
`Fintype.card F ^ (n - 1) - 1`. -/
theorem card_hyperplaneMulDiffSet {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {n : ℕ} (_hn : 1 ≤ n) (hn_dim : Module.finrank F E = n)
    {T : E →ₗ[F] F} (hT : T ≠ 0) :
    #(hyperplaneMulDiffSet F E T) = Fintype.card F ^ (n - 1) - 1 := by
  classical
  have heq :
      hyperplaneMulDiffSet F E T =
        univ.filter fun x : Eˣ ↦ (x : E) ∈ LinearMap.ker T := by
    ext x
    simp [LinearMap.mem_ker]
  rw [heq, card_units_mem_submodule (LinearMap.ker T),
    finrank_ker_dual_eq_sub_one hn_dim hT]

/-- For a nonzero `F`-linear functional `T : E →ₗ[F] F` on an `n`-dimensional finite field
extension `E / F` (`2 ≤ n`) and any unit `y : Eˣ` not lying in the subfield `F`, the
multiplicative difference count of `hyperplaneMulDiffSet F E T` at `y` equals
`Fintype.card F ^ (n - 2) - 1`. -/
theorem mulDiffCount_hyperplaneMulDiffSet {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    {n : ℕ} (hn : 2 ≤ n) (hn_dim : Module.finrank F E = n)
    {T : E →ₗ[F] F} (hT : T ≠ 0)
    {y : Eˣ} (hy : ∀ c : F, (y : E) ≠ algebraMap F E c) :
    mulDiffCount (hyperplaneMulDiffSet F E T) (hyperplaneMulDiffSet F E T) y =
      Fintype.card F ^ (n - 2) - 1 := by
  classical
  let D := hyperplaneMulDiffSet F E T
  let T₂ : E →ₗ[F] F := T.comp (LinearMap.mulLeft F (y⁻¹ : E))
  have hT₂ : T₂ ≠ 0 := mulLeft_inv_comp_ne_zero hT y
  let W : Submodule F E := LinearMap.ker T ⊓ LinearMap.ker T₂
  have hbij :
      mulDiffCount D D y = #(univ.filter fun x : Eˣ ↦ (x : E) ∈ W) := by
    rw [mulDiffCount_def]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [mem_filter, mem_product] at hp
      have ha : T (a : E) = 0 := mem_hyperplaneMulDiffSet_iff.mp hp.1.1
      have hb : T (b : E) = 0 := mem_hyperplaneMulDiffSet_iff.mp hp.1.2
      have hby : b = y⁻¹ * a := by
        calc
          b = y⁻¹ * (y * b) := by simp
          _ = y⁻¹ * ((a * b⁻¹) * b) := by rw [hp.2]
          _ = y⁻¹ * a := by simp
      refine mem_filter.mpr ⟨mem_univ _, Submodule.mem_inf.mpr ⟨ha, ?_⟩⟩
      change T ((y⁻¹ : E) * (a : E)) = 0
      have hval : (y⁻¹ : E) * (a : E) = (b : E) := by
        simpa using congrArg Units.val hby.symm
      rw [hval, hb]
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
      rw [mem_filter] at hp₁ hp₂
      have hb_eq : b₁ = b₂ := by
        calc
          b₁ = y⁻¹ * (y * b₁) := by simp
          _ = y⁻¹ * ((a₁ * b₁⁻¹) * b₁) := by rw [hp₁.2]
          _ = y⁻¹ * a₁ := by simp
          _ = y⁻¹ * ((a₁ * b₂⁻¹) * b₂) := by simp
          _ = y⁻¹ * (y * b₂) := by rw [hp₂.2]
          _ = b₂ := by simp
      exact Prod.ext rfl hb_eq
    · intro x hx
      rw [mem_filter] at hx
      rcases Submodule.mem_inf.mp hx.2 with ⟨hx₁, hx₂⟩
      refine ⟨(x, y⁻¹ * x), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
      · exact mem_hyperplaneMulDiffSet_iff.mpr hx₁
      · rw [mem_hyperplaneMulDiffSet_iff, Units.val_mul, Units.val_inv_eq_inv_val]
        exact hx₂
      · dsimp only
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hs_dim : Module.finrank F E = (n - 1) + 1 := by omega
  let _ : Finite (Module.Dual F E) := Module.finite_of_finite F
  let _ : Finite (Projectivization F (Module.Dual F E)) :=
    Projectivization.finite_of_finite F (Module.Dual F E)
  let _ : Fintype (Projectivization F (Module.Dual F E)) := Fintype.ofFinite _
  have hfam := isHyperplaneFamily_hyperplaneOfDualRay (F := F) (V := E) hs_dim
  let p₁ := Projectivization.mk F T hT
  let p₂ := Projectivization.mk F T₂ hT₂
  have hp_ne : p₁ ≠ p₂ := by
    intro heq
    apply ker_ne_ker_mulLeft_inv hT hy
    have hray := congrArg hyperplaneOfDualRay heq
    simpa [p₁, p₂, hyperplaneOfDualRay_mk] using hray
  have hW_dim : Module.finrank F W = n - 2 := by
    have hinf := hfam.finrank_inf_eq hp_ne
    have hW_eq :
        hyperplaneOfDualRay p₁ ⊓ hyperplaneOfDualRay p₂ = W := by
      simp [p₁, p₂, W, hyperplaneOfDualRay_mk]
    rw [hW_eq] at hinf
    omega
  rw [hbij, card_units_mem_submodule W, hW_dim]

/-- Over a finite field `F` of cardinality `2`, the multiplicative difference count of
`hyperplaneMulDiffSet F E T` at every non-identity unit `y ≠ 1` equals `2 ^ (n - 2) - 1`. -/
theorem mulDiffCount_hyperplaneMulDiffSet_of_card_eq_two {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hq : Fintype.card F = 2) {n : ℕ} (hn : 2 ≤ n) (hn_dim : Module.finrank F E = n)
    {T : E →ₗ[F] F} (hT : T ≠ 0) {y : Eˣ} (hy : y ≠ 1) :
    mulDiffCount (hyperplaneMulDiffSet F E T) (hyperplaneMulDiffSet F E T) y =
      2 ^ (n - 2) - 1 := by
  have hy_not_F : ∀ c : F, (y : E) ≠ algebraMap F E c := by
    intro c hc
    have huniv : ({0, 1} : Finset F) = univ := by
      refine eq_univ_of_card _ ?_
      rw [card_pair zero_ne_one, hq]
    have hc_mem : c ∈ ({0, 1} : Finset F) := by
      rw [huniv]
      exact mem_univ c
    simp only [mem_insert, mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl
    · rw [map_zero] at hc
      exact Units.ne_zero y hc
    · rw [map_one] at hc
      exact hy (Units.ext hc)
  rw [mulDiffCount_hyperplaneMulDiffSet hn hn_dim hT hy_not_F, hq]

/-- For an `n`-dimensional extension `E` (`3 ≤ n`) of a finite field `F` of cardinality `2` and any
nonzero `F`-linear functional `T : E →ₗ[F] F`, `hyperplaneMulDiffSet F E T` is a multiplicative
`(2 ^ n - 1, 2 ^ (n - 1) - 1, 2 ^ (n - 2) - 1)`-difference set in `Eˣ`. -/
theorem isMulDifferenceSet_hyperplaneMulDiffSet {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hq : Fintype.card F = 2) {n : ℕ} (hn : 3 ≤ n) (hn_dim : Module.finrank F E = n)
    {T : E →ₗ[F] F} (hT : T ≠ 0) :
    (hyperplaneMulDiffSet F E T).IsMulDifferenceSet
      (2 ^ n - 1) (2 ^ (n - 1) - 1) (2 ^ (n - 2) - 1) := by
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · rw [Fintype.card_units, Module.card_eq_pow_finrank (K := F) (V := E), hq, hn_dim]
  · rw [card_hyperplaneMulDiffSet (by omega : 1 ≤ n) hn_dim hT, hq]
  · exact mulDiffCount_hyperplaneMulDiffSet_of_card_eq_two hq (by omega : 2 ≤ n) hn_dim hT hy

/-- Every finite field `E` of cardinality `2 ^ n` with `3 ≤ n` admits a multiplicative
`(2 ^ n - 1, 2 ^ (n - 1) - 1, 2 ^ (n - 2) - 1)`-difference set in `Eˣ`. -/
theorem exists_singerMulDifferenceSet_two_pow {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card E = 2 ^ n) :
    ∃ D : Finset Eˣ, D.IsMulDifferenceSet (2 ^ n - 1) (2 ^ (n - 1) - 1) (2 ^ (n - 2) - 1) := by
  classical
  have hchar : CharP E 2 := by
    obtain ⟨k, hprime_rc, hk⟩ := FiniteField.card E (ringChar E)
    rw [hcard] at hk
    have hdvd : ringChar E ∣ 2 :=
      hprime_rc.dvd_of_dvd_pow (hk ▸ dvd_pow_self (ringChar E) k.ne_zero)
    have hrc_eq : ringChar E = 2 := (Nat.prime_dvd_prime_iff_eq hprime_rc Nat.prime_two).mp hdvd
    rw [← hrc_eq]
    exact ringChar.charP E
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have hn_dim : Module.finrank (ZMod 2) E = n := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := E)
    rw [hcard, ZMod.card] at hc
    exact Nat.pow_right_injective (by decide : 1 < 2) hc.symm
  let b := Module.Free.chooseBasis (ZMod 2) E
  have hnonempty : Nonempty (Module.Free.ChooseBasisIndex (ZMod 2) E) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : Module.finrank (ZMod 2) E = 0 := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero]
    omega
  obtain ⟨i₀⟩ := hnonempty
  let T : E →ₗ[ZMod 2] ZMod 2 := b.coord i₀
  have hT : T ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (b i₀)
    simp [T] at h1
  exact ⟨hyperplaneMulDiffSet (ZMod 2) E T,
    isMulDifferenceSet_hyperplaneMulDiffSet (ZMod.card 2) hn hn_dim hT⟩

/-- For every `n ≥ 3`, `(GaloisField 2 n)ˣ` admits a multiplicative
`(2 ^ n - 1, 2 ^ (n - 1) - 1, 2 ^ (n - 2) - 1)`-difference set. -/
theorem exists_singerMulDifferenceSet_galoisField_two {n : ℕ} (hn : 3 ≤ n)
    [Fintype (GaloisField 2 n)] [DecidableEq (GaloisField 2 n)] :
    ∃ D : Finset (GaloisField 2 n)ˣ,
      D.IsMulDifferenceSet (2 ^ n - 1) (2 ^ (n - 1) - 1) (2 ^ (n - 2) - 1) := by
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n := n) (by omega : n ≠ 0)]
  exact exists_singerMulDifferenceSet_two_pow hn hcard

/-- Every finite field `E` of cardinality `8` admits a multiplicative `(7, 3, 1)`-difference set in
`Eˣ`. -/
theorem exists_singerMulDifferenceSet_of_card_eight {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] (hcard : Fintype.card E = 8) :
    ∃ D : Finset Eˣ, D.IsMulDifferenceSet 7 3 1 := by
  have hcard' : Fintype.card E = 2 ^ 3 := by omega
  simpa using exists_singerMulDifferenceSet_two_pow (by decide : 3 ≤ 3) hcard'

/-- The Galois field `GaloisField 2 3` has cardinality `8`. -/
theorem natCard_galoisField_two_three : Nat.card (GaloisField 2 3) = 8 := by
  simpa using GaloisField.card 2 (n := 3) (by decide : 3 ≠ 0)

end HyperplaneMulDiffSet

end Finset
