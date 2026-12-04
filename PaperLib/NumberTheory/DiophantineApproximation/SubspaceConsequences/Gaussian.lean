module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

import PaperLib.NumberTheory.DiophantineApproximation.SchmidtSubspace
import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Hyperplane
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.Analysis.Complex.Minpoly

/-!
# Schmidt's Subspace Theorem over the Gaussian Integers

Proves Schmidt's Subspace Theorem over `GaussianInt` (`ℤ[i]`) and `ℚ⟮Complex.I⟯ ⊆ ℂ` in Lean with
standard axioms
 from `NumberField.schmidt_subspace_theorem`, in both single-family and two-family
forms, returning both proper `ℂ`-subspaces of `ℂ^ι` and finite sets of nonzero Gaussian-integer
normal vectors. Includes sharpness under standard Lean axioms counterexamples at dimension
`Fintype.card ι = 1`
and a positive `[Nontrivial]` witness on `Fin 2`.

## Main declarations

- **Gaussian rationals & height setup**: `GaussianInt.field`, `GaussianInt.numberField_field`,
  `GaussianInt.finrank_field`, `GaussianInt.toField`, `GaussianInt.toField_def`,
  `GaussianInt.coe_toField`, `GaussianInt.toField_inj`, `GaussianInt.toField_eq_zero`,
  `GaussianInt.isIntegral_toField`, `GaussianInt.toRingOfIntegers`,
  `GaussianInt.toRingOfIntegers_def`, `GaussianInt.coe_toRingOfIntegers`,
  `GaussianInt.norm_embedding_toField`, `GaussianInt.infinitePlace_toField`,
  `GaussianInt.infinitePlace`, `GaussianInt.infinitePlace_def`, `GaussianInt.infinitePlace_apply`,
  `GaussianInt.isComplex_infinitePlace`, `GaussianInt.mult_infinitePlace`,
  `GaussianInt.mulHeight_toField_le`.
- **Single-family Gaussian Subspace Theorem**: `GaussianInt.schmidt_subspace_theorem_rat`,
  `GaussianInt.schmidt_subspace_theorem`, `GaussianInt.schmidt_subspace_theorem_lt`.
- **Two-family Gaussian Subspace Theorem**:
  `GaussianInt.schmidt_subspace_theorem_two_families_rat`,
  `GaussianInt.schmidt_subspace_theorem_two_families_rat_lt`,
  `GaussianInt.schmidt_subspace_theorem_two_families_le`,
  `GaussianInt.schmidt_subspace_theorem_two_families`.
- **Sharpness & positive witnesses**: `GaussianInt.not_schmidt_subspace_two_families_card_one`,
  `GaussianInt.not_schmidt_subspace_two_families_rat_card_one`,
  `GaussianInt.exists_fin_two_schmidt_subspace_witness`.
-/

@[expose] public section

open AbsoluteValue Finset Height IntermediateField Module NumberField Polynomial Real
open scoped IntermediateField

namespace GaussianInt

/-! ### The Gaussian Rational Field `ℚ(i)`, Infinite Place, and Height Bound -/

/-- The Gaussian rational field `ℚ⟮Complex.I⟯` as an `IntermediateField ℚ ℂ`. -/
noncomputable abbrev field : IntermediateField ℚ ℂ := ℚ⟮Complex.I⟯

/-- `GaussianInt.field` (`ℚ(i)`) is a number field of degree `2` over `ℚ`. -/
instance numberField_field : NumberField field :=
  let _ : FiniteDimensional ℚ field := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  {}

/-- The degree `[ℚ(i) : ℚ]` equals `2`. -/
theorem finrank_field : Module.finrank ℚ field = 2 := by
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) :=
    Polynomial.irreducible_X_sq_add_one ℚ
  rw [IntermediateField.adjoin.finrank (Complex.isIntegral_I ℚ),
    Complex.minpoly_I hirr]
  norm_num [Polynomial.natDegree_X_pow_add_C]

/-- The canonical ring embedding `ℤ[i] →+* ℚ(i)` sending `a + b i` to `⟨a + b i, ...⟩`. -/
noncomputable def toField : GaussianInt →+* field where
  toFun a := ⟨(a : ℂ), by
    rw [GaussianInt.toComplex_def]
    exact add_mem (IntermediateField.algebraMap_mem field (a.re : ℚ))
      (mul_mem (IntermediateField.algebraMap_mem field (a.im : ℚ))
        (IntermediateField.mem_adjoin_simple_self ℚ Complex.I))⟩
  map_one' := Subtype.ext GaussianInt.toComplex_one
  map_mul' x y := Subtype.ext (GaussianInt.toComplex_mul x y)
  map_zero' := Subtype.ext GaussianInt.toComplex_zero
  map_add' x y := Subtype.ext (GaussianInt.toComplex_add x y)

/-- Unfolding equation for `GaussianInt.toField` inside `ℂ`. -/
theorem toField_def (a : GaussianInt) :
    toField a = ⟨(a : ℂ), (toField a).2⟩ :=
  rfl

@[simp, grind =]
theorem coe_toField (a : GaussianInt) : ((toField a : field) : ℂ) = (a : ℂ) :=
  rfl

@[simp, grind =]
theorem toField_inj {a b : GaussianInt} : toField a = toField b ↔ a = b := by
  rw [Subtype.ext_iff, coe_toField, coe_toField, GaussianInt.toComplex_inj]

@[simp, grind =]
theorem toField_eq_zero {a : GaussianInt} : toField a = 0 ↔ a = 0 := by
  rw [← map_zero toField, toField_inj]

/-- Every element in the image of `GaussianInt.toField` is integral over `ℤ`. -/
theorem isIntegral_toField (a : GaussianInt) : IsIntegral ℤ (toField a) := by
  have hre : IsIntegral ℤ ((a.re : ℤ) : field) := isIntegral_intCast a.re
  have him : IsIntegral ℤ ((a.im : ℤ) : field) := isIntegral_intCast a.im
  let iK : field := AdjoinSimple.gen ℚ Complex.I
  have hi : IsIntegral ℤ iK := by
    refine ⟨X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, ?_⟩
    ext; simp [iK]
  have heq : toField a = (a.re : field) + (a.im : field) * iK := by
    ext; simp [iK, GaussianInt.toComplex_def]
  rw [heq]
  exact hre.add (him.mul hi)

/-- The canonical ring homomorphism from `GaussianInt` into the ring of integers `𝓞 field`. -/
noncomputable def toRingOfIntegers : GaussianInt →+* 𝓞 field where
  toFun a := ⟨toField a, isIntegral_toField a⟩
  map_one' := Subtype.ext (map_one toField)
  map_mul' x y := Subtype.ext (map_mul toField x y)
  map_zero' := Subtype.ext (map_zero toField)
  map_add' x y := Subtype.ext (map_add toField x y)

/-- Unfolding equation for `GaussianInt.toRingOfIntegers`. -/
theorem toRingOfIntegers_def (a : GaussianInt) :
    toRingOfIntegers a = ⟨toField a, isIntegral_toField a⟩ :=
  rfl

@[simp, grind =]
theorem coe_toRingOfIntegers (a : GaussianInt) :
    ((toRingOfIntegers a : 𝓞 field) : field) = toField a :=
  rfl

/-- Every complex embedding `σ : ℚ(i) →+* ℂ` preserves the Euclidean norm of Gaussian integers:
`‖σ (toField a)‖ = ‖(a : ℂ)‖`. -/
theorem norm_embedding_toField (σ : field →+* ℂ) (a : GaussianInt) :
    ‖σ (toField a)‖ = ‖(a : ℂ)‖ := by
  let iK : field := AdjoinSimple.gen ℚ Complex.I
  have hi_sq : (σ iK) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, show iK ^ 2 = -1 by ext; simp [iK], map_neg, map_one, Complex.I_sq]
  have heq : toField a = (a.re : field) + (a.im : field) * iK := by
    ext; simp [iK, GaussianInt.toComplex_def]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi_sq with hpos | hneg
  · have hσ : σ (toField a) = (a : ℂ) := by
      rw [heq, map_add, map_mul, map_intCast, map_intCast, hpos, GaussianInt.toComplex_def]
    rw [hσ]
  · have hσ : σ (toField a) = starRingEnd ℂ (a : ℂ) := by
      rw [heq, map_add, map_mul, map_intCast, map_intCast, hneg, ← GaussianInt.toComplex_star]
      cases a; simp [GaussianInt.toComplex_def, mul_neg]
    rw [hσ, Complex.norm_conj]

/-- At every infinite place `w` of `ℚ(i)`, the valuation of `toField a` equals `‖(a : ℂ)‖`. -/
@[simp]
theorem infinitePlace_toField (w : InfinitePlace field) (a : GaussianInt) :
    w (toField a) = ‖(a : ℂ)‖ := by
  rw [← w.norm_embedding_eq, norm_embedding_toField]

/-- The canonical complex infinite place of `ℚ(i)` induced by the inclusion `ℚ(i) ↪ ℂ`. -/
noncomputable def infinitePlace : InfinitePlace field :=
  InfinitePlace.mk field.val.toRingHom

/-- Unfolding equation for `GaussianInt.infinitePlace`. -/
theorem infinitePlace_def : infinitePlace = InfinitePlace.mk field.val.toRingHom :=
  rfl

@[simp, grind =]
theorem infinitePlace_apply (z : field) : infinitePlace z = ‖(z : ℂ)‖ :=
  rfl

/-- `GaussianInt.infinitePlace` is a complex infinite place. -/
theorem isComplex_infinitePlace : infinitePlace.IsComplex := by
  rw [infinitePlace_def, InfinitePlace.isComplex_mk_iff, ComplexEmbedding.isReal_iff]
  intro h
  have hi := congrArg (fun f : field →+* ℂ ↦ f (AdjoinSimple.gen ℚ Complex.I)) h
  simp only [ComplexEmbedding.conjugate_coe_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    IntermediateField.coe_val, AdjoinSimple.coe_gen, Complex.conj_I] at hi
  have him := congrArg Complex.im hi
  norm_num at him

/-- `GaussianInt.infinitePlace` has multiplicity `2`. -/
@[simp, grind =]
theorem mult_infinitePlace : infinitePlace.mult = 2 :=
  isComplex_infinitePlace.mult_eq_two

/-- For any nonzero tuple `β : ι → GaussianInt`, the relative multiplicative Weil height of
`j ↦ toField (β j)` over `ℚ(i)` is at most `(⨆ j, ‖(β j : ℂ)‖) ^ 2`. -/
theorem mulHeight_toField_le {ι : Type*} [Finite ι] {β : ι → GaussianInt} (hβ : β ≠ 0) :
    Height.mulHeight (fun j ↦ toField (β j)) ≤ (⨆ j : ι, ‖(β j : ℂ)‖) ^ 2 := by
  let y : ι → 𝓞 field := fun j ↦ toRingOfIntegers (β j)
  have hy : y ≠ 0 := fun h0 ↦ hβ (funext fun j ↦ by
    have hj := congrArg (fun u : 𝓞 field ↦ (u : field)) (congrFun h0 j)
    simpa [y] using hj)
  have hcoe : (fun j ↦ toField (β j)) = fun j ↦ (y j : field) := rfl
  rw [hcoe, ← finrank_field]
  refine NumberField.mulHeight_le_pow_finrank_of_forall_le hy fun j w ↦ ?_
  change w (toField (β j)) ≤ ⨆ k : ι, ‖(β k : ℂ)‖
  rw [infinitePlace_toField]
  exact le_ciSup (Finite.bddAbove_range fun k : ι ↦ ‖(β k : ℂ)‖) j

/-! ### Private Denominator-Clearing & Hyperplane Helpers -/

section PrivateHelpers

private lemma norm_toComplex_ge_one_of_ne_zero {a : GaussianInt} (ha : a ≠ 0) :
    (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
  have hpos : (1 : ℤ) ≤ a.norm := GaussianInt.norm_pos.mpr ha
  have hsq : (1 : ℝ) ≤ ‖(a : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
    exact_mod_cast hpos
  nlinarith [_root_.norm_nonneg (a : ℂ)]

private lemma exists_gaussianInt_den_mul (z : field) :
    ∃ d : GaussianInt, d ≠ 0 ∧ ∃ c : GaussianInt, toField d * z = toField c := by
  let pb := IntermediateField.adjoin.powerBasis (Complex.isIntegral_I ℚ)
  have hdim : pb.dim = 2 := by
    rw [IntermediateField.adjoin.powerBasis_dim]
    have h := finrank_field
    rwa [IntermediateField.adjoin.finrank (Complex.isIntegral_I ℚ)] at h
  let idx0 : Fin pb.dim := ⟨0, by omega⟩
  let idx1 : Fin pb.dim := ⟨1, by omega⟩
  let q0 : ℚ := pb.basis.repr z idx0
  let q1 : ℚ := pb.basis.repr z idx1
  have hz_eq :
      z = algebraMap ℚ field q0 + algebraMap ℚ field q1 * AdjoinSimple.gen ℚ Complex.I := by
    have huniv : (Finset.univ : Finset (Fin pb.dim)) = {idx0, idx1} := by
      ext ⟨val, hlt⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (show val = 0 ∨ val = 1 by have := hlt.trans_eq hdim; omega) with rfl | rfl <;>
        simp [idx0, idx1]
    have hne01 : idx0 ≠ idx1 := fun h ↦ by have := congrArg Fin.val h; simp [idx0, idx1] at this
    rw [(pb.basis.sum_repr z).symm, huniv, Finset.sum_pair hne01]
    have hb0 : pb.basis idx0 = 1 := by simp [idx0, PowerBasis.basis_eq_pow]
    have hb1 : pb.basis idx1 = AdjoinSimple.gen ℚ Complex.I := by
      simp [idx1, PowerBasis.basis_eq_pow, pb, IntermediateField.adjoin.powerBasis_gen]
    rw [hb0, hb1]; simp [q0, q1, Algebra.smul_def]
  let d : GaussianInt := ((q0.den * q1.den : ℕ) : GaussianInt)
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have hre := congrArg Zsqrtd.re h0
    have hpos := Nat.mul_pos q0.den_pos q1.den_pos
    simp [d] at hre
  refine ⟨d, hd_ne, ⟨q0.num * (q1.den : ℤ), q1.num * (q0.den : ℤ)⟩, ?_⟩
  ext
  simp only [coe_toField, IntermediateField.coe_add, IntermediateField.coe_mul, hz_eq]
  have hdC : (d : ℂ) = (q0.den : ℂ) * (q1.den : ℂ) := by simp [d]
  have hr0 : (q0.den : ℂ) * (q0 : ℂ) = (q0.num : ℂ) := by exact_mod_cast Rat.den_mul_eq_num q0
  have hr1 : (q1.den : ℂ) * (q1 : ℂ) = (q1.num : ℂ) := by exact_mod_cast Rat.den_mul_eq_num q1
  rw [hdC, show ((algebraMap ℚ field q0 : field) : ℂ) = (q0 : ℂ) from rfl,
    show ((algebraMap ℚ field q1 : field) : ℂ) = (q1 : ℂ) from rfl,
    show ((AdjoinSimple.gen ℚ Complex.I : field) : ℂ) = Complex.I from rfl,
    GaussianInt.toComplex_def']
  push_cast
  linear_combination (q1.den : ℂ) * hr0 + (q0.den : ℂ) * Complex.I * hr1

private lemma exists_gaussianInt_hyperplane_of_ne_top {ι : Type*} [Fintype ι]
    {W : Submodule field (ι → field)} (hW : W ≠ ⊤) :
    ∃ c : ι → GaussianInt, c ≠ 0 ∧
      ∀ y ∈ W, ∑ j : ι, toField (c j) * y j = 0 := by
  classical
  obtain ⟨φ, hφ_ne, hφ_le⟩ := Projectivization.exists_ne_zero_le_ker_of_ne_top hW
  have hdecomp (u : ι → field) : u = ∑ j : ι, u j • Pi.single j (1 : field) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv_ne : (fun j : ι ↦ φ (Pi.single j 1)) ≠ 0 := fun h0 ↦ hφ_ne <| LinearMap.ext fun u ↦ by
    rw [hdecomp u, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [map_smul, congrFun h0 j, Pi.zero_apply, smul_zero]
  choose d hd_ne g hg using fun j : ι ↦ exists_gaussianInt_den_mul (φ (Pi.single j 1))
  let D : GaussianInt := ∏ j : ι, d j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne j
  have hdvd (j : ι) : ∃ q : GaussianInt, D = d j * q :=
    Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  choose q hq using hdvd
  let c : ι → GaussianInt := fun j ↦ q j * g j
  have hc_eq (j : ι) : toField (c j) = toField D * φ (Pi.single j 1) := by
    dsimp only [c]
    rw [map_mul, ← hg j, hq j, map_mul]
    ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ hv_ne <| funext fun j ↦ by
    have hj := hc_eq j
    rw [congrFun hc0 j, Pi.zero_apply, map_zero] at hj
    exact (mul_eq_zero.mp hj.symm).resolve_left (toField_eq_zero.not.mpr hD_ne)
  refine ⟨c, hc_ne, fun y hy ↦ ?_⟩
  have hφy : φ y = 0 := hφ_le hy
  have hsum : (∑ j : ι, φ (Pi.single j 1) * y j) = φ y := by
    conv_rhs => rw [hdecomp y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  calc ∑ j : ι, toField (c j) * y j
      = toField D * ∑ j : ι, φ (Pi.single j 1) * y j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j, mul_assoc]
    _ = 0 := by rw [hsum, hφy, mul_zero]

private noncomputable def gaussianHyperplaneForm {ι : Type*} [Fintype ι]
    (c : ι → GaussianInt) : Module.Dual ℂ (ι → ℂ) :=
  ∑ j : ι, (c j : ℂ) • LinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) j

private noncomputable def gaussianHyperplaneSubmodule {ι : Type*} [Fintype ι]
    (c : ι → GaussianInt) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker (gaussianHyperplaneForm c)

private lemma gaussianHyperplaneSubmodule_ne_top {ι : Type*} [Fintype ι] {c : ι → GaussianInt}
    (hc : c ≠ 0) : gaussianHyperplaneSubmodule c ≠ ⊤ := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  intro htop
  have hmem : Pi.single j₀ (1 : ℂ) ∈ gaussianHyperplaneSubmodule c := by
    rw [htop]; trivial
  rw [gaussianHyperplaneSubmodule, LinearMap.mem_ker, gaussianHyperplaneForm] at hmem
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hmem
  exact hj₀ (GaussianInt.toComplex_eq_zero.mp hmem)

private lemma mem_gaussianHyperplaneSubmodule_of_sum_eq_zero {ι : Type*} [Fintype ι]
    {c β : ι → GaussianInt} (hsum : ∑ j : ι, c j * β j = 0) :
    (fun j ↦ (β j : ℂ)) ∈ gaussianHyperplaneSubmodule c := by
  rw [gaussianHyperplaneSubmodule, LinearMap.mem_ker, gaussianHyperplaneForm]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have hC := congrArg GaussianInt.toComplex hsum
  simpa [map_sum, GaussianInt.toComplex_mul] using hC

private lemma prod_mul_le_rpow_split {A B M ε : ℝ} (hM : 0 < M) (hle : A * B ≤ M ^ (-ε)) :
    A ≤ M ^ (-ε / 2) ∨ B ≤ M ^ (-ε / 2) := by
  by_contra hall
  push Not at hall
  have hmul : M ^ (-ε / 2) * M ^ (-ε / 2) < A * B :=
    mul_lt_mul'' hall.1 hall.2 (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hM.le _)
  rw [← Real.rpow_add hM, show -ε / 2 + -ε / 2 = -ε by ring] at hmul
  linarith

private lemma not_lt_zero_rpow_at_zero {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 < ε)
    (hlt : P < (⨆ j : ι, ‖(((0 : ι → GaussianInt) j) : ℂ)‖) ^ (-ε)) : False := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsup0 : (⨆ j : ι, ‖(((0 : ι → GaussianInt) j) : ℂ)‖) = 0 := by simp
  rw [hsup0, Real.zero_rpow (by linarith)] at hlt
  exact not_lt_of_ge hP hlt

end PrivateHelpers

/-! ### Single-Family Schmidt Subspace Theorem over `ℤ[i]` -/

/-- **Rational-Normal Schmidt Subspace Theorem over the Gaussian Integers**: let `2 ≤ card ι`,
let `L : ι → Module.Dual ℂ (ι → ℂ)` be `ℂ`-linearly independent linear forms whose matrix entries
`L i (Pi.single j 1)` are algebraic over `ℚ`, and let `ε > 0`. Then there exists a finite set
`H : Finset (ι → GaussianInt)` of nonzero Gaussian-integer normal vectors such that every nonzero
`β : ι → GaussianInt` satisfying `(∏ i, ‖L i (β)‖) ≤ (⨆ j, ‖β j‖) ^ (-ε)` satisfies
`∑ j, c j * β j = 0` for some `c ∈ H`. -/
theorem schmidt_subspace_theorem_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L : ι → Module.Dual ℂ (ι → ℂ)) (hL : LinearIndependent ℂ L)
    (halg : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (ι → GaussianInt), (∀ c ∈ H, c ≠ 0) ∧
      ∀ β : ι → GaussianInt, β ≠ 0 →
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) ≤ (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ c ∈ H, ∑ j, c j * β j = 0 := by
  let S : Set ℂ := insert Complex.I (Set.range fun p : ι × ι ↦ L p.1 (Pi.single p.2 1))
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hF_alg_Q : Algebra.IsAlgebraic ℚ F := IntermediateField.isAlgebraic_adjoin <| by
    rintro z (rfl | ⟨⟨i, j⟩, rfl⟩)
    · exact Complex.isIntegral_I ℚ
    · exact (halg i j).isIntegral
  have hle : field ≤ F := IntermediateField.adjoin_simple_le_iff.mpr
    (IntermediateField.subset_adjoin ℚ S (Set.mem_insert Complex.I _))
  let _ : Algebra field F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ field F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower field F ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic field F :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := field) (A := F)
  let wF : AbsoluteValue F ℝ := (NormedField.toAbsoluteValue ℂ).under F
  have hwF_apply (u : F) : wF u = ‖(u : ℂ)‖ := by
    simp [wF, AbsoluteValue.under_apply]
  have hwF_lies : wF.LiesOver infinitePlace.1 := ⟨by
    ext z
    rw [AbsoluteValue.under_apply, hwF_apply, ← InfinitePlace.coe_apply, infinitePlace_apply]
    rfl⟩
  let cF : ι → ι → F := fun i j ↦
    ⟨L i (Pi.single j 1),
      IntermediateField.subset_adjoin ℚ S (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  let LF : ι → Module.Dual F (ι → F) :=
    fun i ↦ ∑ j : ι, cF i j • LinearMap.proj (R := F) (φ := fun _ : ι ↦ F) j
  have hLF_apply (i : ι) (y : ι → F) : (LF i y : ℂ) = L i (fun j ↦ (y j : ℂ)) := by
    rw [show (fun j : ι ↦ (y j : ℂ)) = ∑ j : ι, (y j : ℂ) • Pi.single j (1 : ℂ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    have hcoe : (LF i y : ℂ) = ∑ j : ι, (cF i j : ℂ) * (y j : ℂ) := by
      change (algebraMap F ℂ) (LF i y) = _
      simp only [LF, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
        map_sum, map_mul]
      rfl
    rw [hcoe]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hLF_li : LinearIndependent F LF := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have haC : ∑ j : ι, (a j : ℂ) • L j = 0 := LinearMap.pi_ext' fun k ↦ LinearMap.ext_ring <| by
      have hk := congrArg (algebraMap F ℂ) (LinearMap.congr_fun ha (Pi.single k (1 : F)))
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        map_sum, map_mul, map_zero, LinearMap.comp_apply, LinearMap.single_apply] at hk ⊢
      convert hk using 2 with j
      change (a j : ℂ) * L j (Pi.single k 1) = (a j : ℂ) * (LF j (Pi.single k 1) : ℂ)
      rw [hLF_apply]
      congr 2; ext m; by_cases hmk : m = k <;> simp [hmk]
    exact Subtype.ext (Fintype.linearIndependent_iff.mp hL (fun j ↦ (a j : ℂ)) haC i)
  obtain ⟨T, hT_prop, hT_cov⟩ := NumberField.schmidt_subspace_theorem
    (K := field) (F := F) (ι := ι) hι {infinitePlace} ∅ (fun _ ↦ wF)
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hwF_lies)
    (fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
    (fun _ ↦ LF) (fun _ _ ↦ hLF_li) (fun _ hv ↦ (Finset.notMem_empty _ hv).elim) hε
  classical
  choose cOf hcOf_ne hcOf_vanish using fun W : {W // W ∈ T} ↦
    exists_gaussianInt_hyperplane_of_ne_top (hT_prop W.1 W.2)
  refine ⟨Finset.univ.image cOf, fun c hc ↦ ?_, fun β hβ hprod ↦ ?_⟩
  · obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hc
    exact hcOf_ne W
  · let x : ι → field := fun j ↦ toField (β j)
    have hx : x ≠ 0 := fun h0 ↦ hβ (funext fun j ↦ toField_eq_zero.mp (congrFun h0 j))
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hβ
    set M : ℝ := ⨆ j : ι, ‖(β j : ℂ)‖
    have hM_ge_one : 1 ≤ M :=
      (norm_toComplex_ge_one_of_ne_zero hj₀).trans
        (le_ciSup (Finite.bddAbove_range fun j : ι ↦ ‖(β j : ℂ)‖) j₀)
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
    have hsup : (⨆ j : ι, infinitePlace (x j)) = M := rfl
    have hHx_le : Height.mulHeight x ≤ M ^ 2 := mulHeight_toField_le hβ
    have happrox : NumberField.approxProd {infinitePlace} ∅ (fun _ ↦ wF) (fun _ ↦ LF) x ≤
        Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
      rw [NumberField.approxProd_def, Finset.prod_empty, mul_one, Finset.prod_singleton,
        mult_infinitePlace, hsup, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
      have hnum : (∏ i : ι, wF (LF i fun j ↦ algebraMap field F (x j))) =
          ∏ i : ι, ‖L i fun j ↦ (β j : ℂ)‖ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hwF_apply, hLF_apply]
        rfl
      rw [hnum]
      have hbase : (∏ i : ι, ‖L i fun j ↦ (β j : ℂ)‖) / M ^ Fintype.card ι ≤
          M ^ (-(Fintype.card ι : ℝ) - ε) :=
        ((div_le_div_of_nonneg_right hprod (by positivity)).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_sub hM_pos]; ring_nf))
      have hsq : ((∏ i : ι, ‖L i fun j ↦ (β j : ℂ)‖) / M ^ Fintype.card ι) ^ 2 ≤
          (M ^ 2) ^ (-(Fintype.card ι : ℝ) - ε) := by
        have hnn : 0 ≤ (∏ i : ι, ‖L i fun j ↦ (β j : ℂ)‖) / M ^ Fintype.card ι :=
          div_nonneg (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _) (by positivity)
        calc ((∏ i : ι, ‖L i fun j ↦ (β j : ℂ)‖) / M ^ Fintype.card ι) ^ 2
            ≤ (M ^ (-(Fintype.card ι : ℝ) - ε)) ^ 2 := pow_le_pow_left₀ hnn hbase 2
          _ = (M ^ 2) ^ (-(Fintype.card ι : ℝ) - ε) := by
              rw [← Real.rpow_natCast (M ^ _), ← Real.rpow_natCast M,
                ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le]
              ring_nf
      exact hsq.trans (Real.rpow_le_rpow_of_nonpos (Height.mulHeight_pos x) hHx_le
        (by have : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hι; linarith))
    obtain ⟨W, hWT, hxW⟩ := hT_cov x hx happrox
    let wSub : {W // W ∈ T} := ⟨W, hWT⟩
    refine ⟨cOf wSub, Finset.mem_image_of_mem cOf (Finset.mem_univ wSub), ?_⟩
    have hvan := hcOf_vanish wSub x hxW
    have hmap : toField (∑ j : ι, cOf wSub j * β j) = 0 := by
      simpa [x, map_sum, map_mul] using hvan
    exact toField_eq_zero.mp hmap

/-- **Schmidt's Subspace Theorem over the Gaussian Integers** (complex subspace form for nonzero
points): let `2 ≤ card ι`, let `L : ι → Module.Dual ℂ (ι → ℂ)` be `ℂ`-linearly independent linear
forms with algebraic matrix entries over `ℚ`, and let `ε > 0`. Then there exists a finite set `T`
of proper `ℂ`-linear subspaces of `ℂ^ι` covering every nonzero `β : ι → GaussianInt` satisfying
`(∏ i, ‖L i (β)‖) ≤ (⨆ j, ‖β j‖) ^ (-ε)`. -/
theorem schmidt_subspace_theorem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L : ι → Module.Dual ℂ (ι → ℂ)) (hL : LinearIndependent ℂ L)
    (halg : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℂ (ι → ℂ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ β : ι → GaussianInt, β ≠ 0 →
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) ≤ (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ W ∈ T, (fun j ↦ (β j : ℂ)) ∈ W := by
  classical
  obtain ⟨H, hH_ne, hH_cov⟩ := schmidt_subspace_theorem_rat hι L hL halg hε
  refine ⟨H.image gaussianHyperplaneSubmodule, fun W hW ↦ ?_, fun β hβ hprod ↦ ?_⟩
  · obtain ⟨c, hcH, rfl⟩ := Finset.mem_image.mp hW
    exact gaussianHyperplaneSubmodule_ne_top (hH_ne c hcH)
  · obtain ⟨c, hcH, hsum⟩ := hH_cov β hβ hprod
    exact ⟨gaussianHyperplaneSubmodule c, Finset.mem_image_of_mem _ hcH,
      mem_gaussianHyperplaneSubmodule_of_sum_eq_zero hsum⟩

/-- Strict-inequality single-family Schmidt Subspace Theorem over `GaussianInt` holding for every
`β : ι → GaussianInt` (without a `β ≠ 0` guard, since `< 0` is impossible at `β = 0`). -/
theorem schmidt_subspace_theorem_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L : ι → Module.Dual ℂ (ι → ℂ)) (hL : LinearIndependent ℂ L)
    (halg : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℂ (ι → ℂ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ β : ι → GaussianInt,
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) < (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ W ∈ T, (fun j ↦ (β j : ℂ)) ∈ W := by
  obtain ⟨T, hT_prop, hT_cov⟩ := schmidt_subspace_theorem hι L hL halg hε
  refine ⟨T, hT_prop, fun β hlt ↦ ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    exact (not_lt_zero_rpow_at_zero hι
      (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _) hε hlt).elim
  · exact hT_cov β hβ hlt.le

/-! ### Two-Family Schmidt Subspace Theorem over `ℤ[i]` -/

/-- **Two-Family Rational-Normal Schmidt Subspace Theorem over the Gaussian Integers**
(weak-inequality form for `β ≠ 0`): given two `ℂ`-linearly independent families `L` and `M` of
linear forms on `ℂ^ι` (`2 ≤ card ι`) with algebraic matrix entries over `ℚ` and `ε > 0`, there
exists a finite set `H` of nonzero Gaussian-integer normal vectors covering every nonzero
`β : ι → GaussianInt` with `(∏ i, ‖L i (β)‖) * (∏ i, ‖M i (β)‖) ≤ (⨆ j, ‖β j‖) ^ (-ε)`. -/
theorem schmidt_subspace_theorem_two_families_rat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L M : ι → Module.Dual ℂ (ι → ℂ))
    (hL : LinearIndependent ℂ L) (hM : LinearIndependent ℂ M)
    (halgL : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1)))
    (halgM : ∀ i j, IsAlgebraic ℚ (M i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (ι → GaussianInt), (∀ c ∈ H, c ≠ 0) ∧
      ∀ β : ι → GaussianInt, β ≠ 0 →
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) * (∏ i, ‖M i fun j ↦ (β j : ℂ)‖) ≤
          (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ c ∈ H, ∑ j, c j * β j = 0 := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨HL, hHL_ne, hHL_cov⟩ := schmidt_subspace_theorem_rat hι L hL halgL hε2
  obtain ⟨HM, hHM_ne, hHM_cov⟩ := schmidt_subspace_theorem_rat hι M hM halgM hε2
  refine ⟨HL ∪ HM, fun c hc ↦ ?_, fun β hβ hprod ↦ ?_⟩
  · rcases Finset.mem_union.mp hc with h1 | h2
    · exact hHL_ne c h1
    · exact hHM_ne c h2
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hβ
    have hsup_pos : 0 < ⨆ j : ι, ‖(β j : ℂ)‖ :=
      zero_lt_one.trans_le ((norm_toComplex_ge_one_of_ne_zero hj₀).trans
        (le_ciSup (Finite.bddAbove_range fun j : ι ↦ ‖(β j : ℂ)‖) j₀))
    have hsplit := prod_mul_le_rpow_split hsup_pos hprod
    rw [show -ε / 2 = -(ε / 2) by ring] at hsplit
    rcases hsplit with hL_le | hM_le
    · obtain ⟨c, hc, hsum⟩ := hHL_cov β hβ hL_le
      exact ⟨c, Finset.mem_union_left _ hc, hsum⟩
    · obtain ⟨c, hc, hsum⟩ := hHM_cov β hβ hM_le
      exact ⟨c, Finset.mem_union_right _ hc, hsum⟩

/-- **Two-Family Rational-Normal Schmidt Subspace Theorem over the Gaussian Integers**
(strict-inequality form for all `β : ι → GaussianInt`, requiring `2 ≤ Fintype.card ι`),
returning nonzero Gaussian-integer normal vectors `H`. -/
theorem schmidt_subspace_theorem_two_families_rat_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L M : ι → Module.Dual ℂ (ι → ℂ))
    (hL : LinearIndependent ℂ L) (hM : LinearIndependent ℂ M)
    (halgL : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1)))
    (halgM : ∀ i j, IsAlgebraic ℚ (M i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset (ι → GaussianInt), (∀ c ∈ H, c ≠ 0) ∧
      ∀ β : ι → GaussianInt,
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) * (∏ i, ‖M i fun j ↦ (β j : ℂ)‖) <
          (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ c ∈ H, ∑ j, c j * β j = 0 := by
  obtain ⟨H, hH_ne, hH_cov⟩ :=
    schmidt_subspace_theorem_two_families_rat hι L M hL hM halgL halgM hε
  refine ⟨H, hH_ne, fun β hlt ↦ ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    exact (not_lt_zero_rpow_at_zero hι (mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)) hε hlt).elim
  · exact hH_cov β hβ hlt.le

/-- **Two-Family Schmidt Subspace Theorem over the Gaussian Integers** (complex subspace form for
nonzero `β : ι → GaussianInt` with `≤`). -/
theorem schmidt_subspace_theorem_two_families_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L M : ι → Module.Dual ℂ (ι → ℂ))
    (hL : LinearIndependent ℂ L) (hM : LinearIndependent ℂ M)
    (halgL : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1)))
    (halgM : ∀ i j, IsAlgebraic ℚ (M i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℂ (ι → ℂ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ β : ι → GaussianInt, β ≠ 0 →
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) * (∏ i, ‖M i fun j ↦ (β j : ℂ)‖) ≤
          (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ W ∈ T, (fun j ↦ (β j : ℂ)) ∈ W := by
  classical
  obtain ⟨H, hH_ne, hH_cov⟩ :=
    schmidt_subspace_theorem_two_families_rat hι L M hL hM halgL halgM hε
  refine ⟨H.image gaussianHyperplaneSubmodule, fun W hW ↦ ?_, fun β hβ hprod ↦ ?_⟩
  · obtain ⟨c, hcH, rfl⟩ := Finset.mem_image.mp hW
    exact gaussianHyperplaneSubmodule_ne_top (hH_ne c hcH)
  · obtain ⟨c, hcH, hsum⟩ := hH_cov β hβ hprod
    exact ⟨gaussianHyperplaneSubmodule c, Finset.mem_image_of_mem _ hcH,
      mem_gaussianHyperplaneSubmodule_of_sum_eq_zero hsum⟩

/-- **Two-Family Schmidt Subspace Theorem over the Gaussian Integers** (repaired with
`2 ≤ Fintype.card ι`): given two `ℂ`-linearly independent families `L` and `M` of linear forms
on `ℂ^ι` (`2 ≤ card ι`) with algebraic matrix entries over `ℚ` and `ε > 0`, there exists a finite
set `T` of proper `ℂ`-linear subspaces of `ℂ^ι` covering every `β : ι → GaussianInt` satisfying
`(∏ i, ‖L i (β)‖) * (∏ i, ‖M i (β)‖) < (⨆ j, ‖β j‖) ^ (-ε)`. -/
theorem schmidt_subspace_theorem_two_families {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (L M : ι → Module.Dual ℂ (ι → ℂ))
    (hL : LinearIndependent ℂ L) (hM : LinearIndependent ℂ M)
    (halgL : ∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1)))
    (halgM : ∀ i j, IsAlgebraic ℚ (M i (Pi.single j 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℂ (ι → ℂ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ β : ι → GaussianInt,
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) * (∏ i, ‖M i fun j ↦ (β j : ℂ)‖) <
          (⨆ j, ‖(β j : ℂ)‖) ^ (-ε) →
        ∃ W ∈ T, (fun j ↦ (β j : ℂ)) ∈ W := by
  obtain ⟨T, hT_prop, hT_cov⟩ :=
    schmidt_subspace_theorem_two_families_le hι L M hL hM halgL halgM hε
  refine ⟨T, hT_prop, fun β hlt ↦ ?_⟩
  by_cases hβ : β = 0
  · subst hβ
    exact (not_lt_zero_rpow_at_zero hι (mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)) hε hlt).elim
  · exact hT_cov β hβ hlt.le

/-! ### Dimension-One Sharpness Counterexamples & Planar Positive Witness -/

/-- Sharpness (under standard Lean axioms) counterexample to the two-family Subspace Theorem when `2
≤ Fintype.card ι`
is omitted: on `ι = Fin 1` (`card ι = 1`), the `ℂ`-linearly independent forms `L 0 = M 0 =
(1 / 2) • proj 0` have rational (hence algebraic over `ℚ`) coefficients, and `ε = 1 > 0`, yet no
finite collection of proper subspaces of `ℂ^1` contains the solution `β = ![1]`. -/
theorem not_schmidt_subspace_two_families_card_one :
    let L : Fin 1 → Module.Dual ℂ (Fin 1 → ℂ) :=
      fun _ ↦ (2⁻¹ : ℂ) • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    LinearIndependent ℂ L ∧
      (∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) ∧
      (0 : ℝ) < 1 ∧
      ¬ ∃ T : Finset (Submodule ℂ (Fin 1 → ℂ)), (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ β : Fin 1 → GaussianInt,
          (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) * (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) <
            (⨆ j, ‖(β j : ℂ)‖) ^ (-(1 : ℝ)) →
          ∃ W ∈ T, (fun j ↦ (β j : ℂ)) ∈ W := by
  intro L
  have hli : LinearIndependent ℂ L := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    fin_cases i
    have h1 := LinearMap.congr_fun ha ![1]
    simp only [L, Fin.sum_univ_one, LinearMap.smul_apply, LinearMap.proj_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, LinearMap.zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by norm_num)
  have halg (i j : Fin 1) : IsAlgebraic ℚ (L i (Pi.single j 1)) := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [show L 0 (Pi.single 0 1) = algebraMap ℚ ℂ (2⁻¹ : ℚ) by simp [L]]
    exact isAlgebraic_algebraMap (2⁻¹ : ℚ)
  refine ⟨hli, halg, zero_lt_one, ?_⟩
  rintro ⟨T, hT_prop, hT_cov⟩
  let β : Fin 1 → GaussianInt := ![1]
  have hsup : (⨆ j : Fin 1, ‖(β j : ℂ)‖) = 1 := by rw [ciSup_unique]; simp [β]
  have hineq : (∏ i : Fin 1, ‖L i fun j ↦ (β j : ℂ)‖) *
      (∏ i : Fin 1, ‖L i fun j ↦ (β j : ℂ)‖) <
      (⨆ j : Fin 1, ‖(β j : ℂ)‖) ^ (-(1 : ℝ)) := by
    rw [hsup, Real.one_rpow, Fin.prod_univ_one]
    simp only [L, β, LinearMap.smul_apply, LinearMap.proj_apply, Matrix.cons_val_zero,
      GaussianInt.toComplex_one, smul_eq_mul, mul_one]
    norm_num
  obtain ⟨W, hWT, hβW⟩ := hT_cov β hineq
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (hT_prop W hWT))
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.lt_one_iff] at hlt
  rw [Submodule.finrank_eq_zero.mp hlt, Submodule.mem_bot] at hβW
  exact one_ne_zero (GaussianInt.toComplex_one ▸ congrFun hβW 0)

/-- Rational-normal-vector counterpart of `not_schmidt_subspace_two_families_card_one` on
`ι = Fin 1`: no finite set `H` of nonzero Gaussian-integer normal vectors satisfies
`∑ j, c j * β j = 0` at `β = ![1]`. -/
theorem not_schmidt_subspace_two_families_rat_card_one :
    let L : Fin 1 → Module.Dual ℂ (Fin 1 → ℂ) :=
      fun _ ↦ (2⁻¹ : ℂ) • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    ¬ ∃ H : Finset (Fin 1 → GaussianInt), (∀ c ∈ H, c ≠ 0) ∧
      ∀ β : Fin 1 → GaussianInt,
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) * (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) <
          (⨆ j, ‖(β j : ℂ)‖) ^ (-(1 : ℝ)) →
        ∃ c ∈ H, ∑ j, c j * β j = 0 := by
  intro L
  rintro ⟨H, hH_ne, hH_cov⟩
  let β : Fin 1 → GaussianInt := ![1]
  have hsup : (⨆ j : Fin 1, ‖(β j : ℂ)‖) = 1 := by
    rw [ciSup_unique]; simp [β]
  obtain ⟨c, hcH, hsum⟩ := hH_cov β <| by
    rw [hsup, Real.one_rpow, Fin.prod_univ_one]
    simp only [L, β, LinearMap.smul_apply, LinearMap.proj_apply, Matrix.cons_val_zero,
      GaussianInt.toComplex_one, smul_eq_mul, mul_one]
    norm_num
  rw [Fin.sum_univ_one, show β 0 = 1 from rfl, mul_one] at hsum
  exact hH_ne c hcH (funext fun j ↦ by fin_cases j; exact hsum)

/-- Positive `[Nontrivial]` planar witness on `ι = Fin 2`: for the linearly independent algebraic
forms `L = ![proj 0 - I • proj 1, proj 1]` and `ε = 1`, there exist a finite set `H` of nonzero
Gaussian-integer normal vectors and a nontrivial solution `β = ![⟨0, 2⟩, ⟨2, 0⟩] ≠ 0` satisfying
the Subspace inequality `(∏ i, ‖L i (β)‖) ≤ (⨆ j, ‖β j‖) ^ (-1)` (indeed `L 0 (β) = 0`) and
covered by `H`. -/
theorem exists_fin_two_schmidt_subspace_witness :
    let L : Fin 2 → Module.Dual ℂ (Fin 2 → ℂ) :=
      ![LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0 -
          Complex.I • LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1,
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1]
    LinearIndependent ℂ L ∧
      (∀ i j, IsAlgebraic ℚ (L i (Pi.single j 1))) ∧
      ∃ (H : Finset (Fin 2 → GaussianInt)) (β : Fin 2 → GaussianInt),
        (∀ c ∈ H, c ≠ 0) ∧
        β ≠ 0 ∧
        (∏ i, ‖L i fun j ↦ (β j : ℂ)‖) ≤ (⨆ j, ‖(β j : ℂ)‖) ^ (-(1 : ℝ)) ∧
        (∀ γ : Fin 2 → GaussianInt, γ ≠ 0 →
          (∏ i, ‖L i fun j ↦ (γ j : ℂ)‖) ≤ (⨆ j, ‖(γ j : ℂ)‖) ^ (-(1 : ℝ)) →
          ∃ c ∈ H, ∑ j, c j * γ j = 0) ∧
        ∃ c ∈ H, ∑ j, c j * β j = 0 := by
  intro L
  have hli : LinearIndependent ℂ L := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    fin_cases i
    · simpa [L, Fin.sum_univ_two] using LinearMap.congr_fun ha ![1, 0]
    · simpa [L, Fin.sum_univ_two] using LinearMap.congr_fun ha ![Complex.I, 1]
  have halg (i j : Fin 2) : IsAlgebraic ℚ (L i (Pi.single j 1)) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · have hval : L 0 (Pi.single 0 1) = algebraMap ℚ ℂ 1 := by simp [L]
      rw [hval]; exact isAlgebraic_algebraMap (1 : ℚ)
    · have hval : L 0 (Pi.single 1 1) = -Complex.I := by simp [L]
      rw [hval]; exact (Complex.isIntegral_I ℚ).isAlgebraic.neg
    · have hval : L 1 (Pi.single 0 1) = algebraMap ℚ ℂ 0 := by simp [L]
      rw [hval]; exact isAlgebraic_algebraMap (0 : ℚ)
    · have hval : L 1 (Pi.single 1 1) = algebraMap ℚ ℂ 1 := by simp [L]
      rw [hval]; exact isAlgebraic_algebraMap (1 : ℚ)
  obtain ⟨H, hH_ne, hH_cov⟩ := schmidt_subspace_theorem_rat (by decide : 2 ≤ Fintype.card (Fin 2))
    L hli halg zero_lt_one
  let β : Fin 2 → GaussianInt := ![⟨0, 2⟩, ⟨2, 0⟩]
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Zsqrtd.re (congrFun h0 1)
    simp [β] at h1
  have hprod0 : (∏ i : Fin 2, ‖L i fun j ↦ (β j : ℂ)‖) = 0 := by
    rw [Fin.prod_univ_two]
    have hL0 : L 0 (fun j ↦ (β j : ℂ)) = 0 := by
      simp [L, β, GaussianInt.toComplex_def]
      ring
    rw [hL0, norm_zero, zero_mul]
  have hineq : (∏ i : Fin 2, ‖L i fun j ↦ (β j : ℂ)‖) ≤
      (⨆ j : Fin 2, ‖(β j : ℂ)‖) ^ (-(1 : ℝ)) := by
    rw [hprod0]
    exact Real.rpow_nonneg (Real.iSup_nonneg fun _ ↦ _root_.norm_nonneg _) _
  exact ⟨hli, halg, H, β, hH_ne, hβ_ne, hineq, hH_cov, hH_cov β hβ_ne hineq⟩

end GaussianInt
