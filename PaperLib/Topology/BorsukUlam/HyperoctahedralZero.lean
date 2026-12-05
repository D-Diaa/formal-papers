module

public import PaperLib.Topology.BorsukUlam.HyperoctahedralStiefel
public import PaperLib.AlgebraicTopology.CharacteristicClass.DualStiefelWhitney
public import PaperLib.Geometry.Discrete.MassPartition.Defs
public import PaperLib.Meta.Megatheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

import PaperLib.Topology.BorsukUlam.CubicalOddZero
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Equivariant Zero Theorem on Stiefel Manifolds and Sharpness Witnesses

The Borel--Milnor--Stasheff--Blagojević--Karasev equivariant zero-existence theorem for
`HyperoctGroup k`-equivariant maps on the Stiefel manifold `TauCeti.stiefel E k` via the Borel
ideal (`Hyperoctahedral.stiefel_equivariant_zero_of_notMem_borelIdeal`, declared as a
`megatheorem`), together with the unconditional $k = 1$ Borsuk--Ulam base case and explicit
nowhere-zero sharpness constructions proved under standard Lean axioms.

## Main declarations

- `Hyperoctahedral.stiefel_equivariant_zero_of_notMem_borelIdeal`: canonical `megatheorem` for
  maps `TauCeti.stiefel E k → SubsetSignRep k 2 × U` outside `AlgebraicTopology.borelIdeal`.
- `Hyperoctahedral.equipartitionPoly_one_one_notMem_musinIdeal`,
  `Hyperoctahedral.exists_zero_fin_one`: unconditional $k = 1$ zero theorem under standard Lean
  axioms.
- `Hyperoctahedral.equipartitionPoly_one_one_sq_mem_musinIdeal`,
  `Hyperoctahedral.exists_nowhereZero_fin_one_two`,
  `Hyperoctahedral.equipartitionPoly_two_two_sq_mem_musinIdeal`,
  `Hyperoctahedral.exists_nowhereZero_fin_two_two`: sharpness constructions in $k = 1$ and
  $k = 2$.
- `Hyperoctahedral.DetSignPair2`, `Hyperoctahedral.weightMult_detSignPair2`,
  `Hyperoctahedral.hyperoctEulerPoly_detSignPair2`,
  `Hyperoctahedral.hyperoctEulerPoly_prod_subsetSign_detSignPair2`,
  `Hyperoctahedral.notMem_borelIdeal_subsetSign_two_one`,
  `Hyperoctahedral.exists_nowhereZero_detPair_fin_two`: sign-twisted pair representation and
  sharpness witness for the `SubsetSignRep k 2` factor.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace
open PaperLib.Topology.BorsukUlam

namespace Hyperoctahedral

universe u v

/-! ### 1. Classical Borel--Milnor--Stasheff--Blagojević--Karasev zero theorem -/

/-- **Equivariant Zero-Existence Theorem on Stiefel Manifolds via the Borel Ideal**: let `E` be a
finite-dimensional real inner product space, let `1 ≤ k ≤ Module.finrank ℝ E`, and let `U` be any
finite-dimensional continuous real `HyperoctGroup k`-representation. If the symmetric Euler
polynomial of `U` (identified via `MvPolynomial.esymmAlgEquiv`) does not belong to the
Grassmannian Borel ideal `AlgebraicTopology.borelIdeal (Module.finrank ℝ E) k`, then every
continuous `HyperoctGroup k`-equivariant map
`f : TauCeti.stiefel E k → SubsetSignRep k 2 × U` vanishes at some orthonormal `k`-frame
`v : TauCeti.stiefel E k`.

References:
* A. Borel, *Sur la cohomologie des espaces fibrés principaux et des espaces homogènes de groupes
  de Lie compacts*, Ann. of Math. (2) **57** (1953), 115–207.
* A. Borel, *Seminar on Transformation Groups*, Ann. of Math. Stud. **46**, Princeton Univ.
  Press, 1960; D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Ann. of Math.
  (2) **94** (1971), 549–572.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Ann. of Math. Stud. **76**,
  Princeton Univ. Press, 1974.
* P. V. M. Blagojević and R. Karasev, *Extensions of theorems of Rattray and Makeev*,
  Topol. Methods Nonlinear Anal. **40** (2012), no. 1, 189–213. -/
megatheorem stiefel_equivariant_zero_of_notMem_borelIdeal
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (hkE : k ≤ Module.finrank ℝ E)
    {U : Type v} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [T2Space U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [FiniteDimensional ℝ U]
    [DistribMulAction (HyperoctGroup k) U] [ContinuousConstSMul (HyperoctGroup k) U]
    [SMulCommClass ℝ (HyperoctGroup k) U]
    (hnot : (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).symm
        ⟨hyperoctEulerPoly k U, isSymmetric_hyperoctEulerPoly k U⟩ ∉
      AlgebraicTopology.borelIdeal (Module.finrank ℝ E) k)
    (f : TauCeti.stiefel E k → SubsetSignRep k 2 × U)
    (hf_cont : Continuous f)
    (hf_eq : ∀ (g : HyperoctGroup k) (v : TauCeti.stiefel E k),
      f (actStiefel g v) = (g • (f v).1, g • (f v).2)) :
    ∃ v : TauCeti.stiefel E k, f v = 0

/-! ### 2. Unconditional `k = 1` Borsuk--Ulam base case and sharpness witnesses -/

/-- For `k = 1, n = 1`,
`PaperLib.MvPolynomial.equipartitionPoly 1 1 ^ m ∉ PaperLib.MvPolynomial.musinIdeal 1 d`
whenever `m ≤ d`. -/
theorem equipartitionPoly_one_one_notMem_musinIdeal {m d : ℕ} (hmd : m ≤ d) :
    PaperLib.MvPolynomial.equipartitionPoly 1 1 ^ m ∉ PaperLib.MvPolynomial.musinIdeal 1 d := by
  have hpoly : PaperLib.MvPolynomial.equipartitionPoly 1 1 ^ m =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 1) m) (1 : ZMod 2) := by
    rw [PaperLib.MvPolynomial.equipartitionPoly_def, Finset.Icc_self, Finset.prod_singleton,
      PaperLib.MvPolynomial.subsetSumFactor_one, Fin.prod_univ_one, MvPolynomial.X_pow_eq_monomial]
  rw [PaperLib.MvPolynomial.notMem_musinIdeal_iff]
  refine ⟨Finsupp.single 0 m, ?_, fun i ↦ ?_⟩
  · rw [hpoly, MvPolynomial.support_monomial]
    split_ifs with h
    · exact absurd h (by decide)
    · exact Finset.mem_singleton_self _
  · rw [Fin.eq_zero i, Finsupp.single_eq_same]
    exact Nat.lt_succ_of_le hmd

private noncomputable def projStiefelOne (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  if hx : ‖x‖ = 1 then
    ⟨fun _ ↦ x, TauCeti.mem_stiefel_iff.mpr
      ⟨fun _ ↦ hx, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩
  else
    ⟨fun _ ↦ EuclideanSpace.single 0 1, TauCeti.mem_stiefel_iff.mpr
      ⟨fun _ ↦ EuclideanSpace.orthonormal_single.1 0,
        fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩

private lemma continuousOn_projStiefelOne (d : ℕ) :
    ContinuousOn (projStiefelOne d) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (⟨fun _ ↦ x.1, TauCeti.mem_stiefel_iff.mpr
        ⟨fun _ ↦ mem_sphere_zero_iff_norm.mp x.2,
          fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩⟩ :
        TauCeti.stiefel (EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_subtype_val) _
  refine hcont.congr fun x ↦ Subtype.ext (funext fun _ ↦ ?_)
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  simp only [Set.domRestrict_apply, projStiefelOne, hx1, ↓reduceDIte]

private lemma projStiefelOne_neg {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    projStiefelOne d (-x) =
      actStiefel (SemidirectProduct.inl (Pi.mulSingle 0 (Equiv.swap false true)))
        (projStiefelOne d x) := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hnx1 : ‖-x‖ = 1 := (norm_neg x).trans hx1
  have hcs : coordSign
      (SemidirectProduct.inl (Pi.mulSingle (0 : Fin 1) (Equiv.swap false true)) :
        HyperoctGroup 1) 0 = -1 := by
    simp [coordSign_def]
  ext i c
  simp only [projStiefelOne, hx1, hnx1, ↓reduceDIte, actStiefel_apply, Fin.eq_zero i,
    hcs, neg_one_smul, PiLp.neg_apply]

/-- Unconditional `k = 1` base case under standard Lean axioms: for `m ≤ d`, every continuous
`HyperoctGroup 1`-equivariant map
`TauCeti.stiefel (EuclideanSpace ℝ (Fin (d + 1))) 1 → WalshRep m 1 1` vanishes at some point. -/
theorem exists_zero_fin_one {m d : ℕ} (hmd : m ≤ d)
    (f : TauCeti.stiefel (EuclideanSpace ℝ (Fin (d + 1))) 1 → WalshRep m 1 1)
    (hf_cont : Continuous f)
    (hf_eq : ∀ (g : HyperoctGroup 1) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin (d + 1))) 1),
      f (actStiefel g v) = g • f v) :
    ∃ v : TauCeti.stiefel (EuclideanSpace ℝ (Fin (d + 1))) 1, f v = 0 := by
  let g : EuclideanSpace ℝ (Fin (d + 1)) → (Fin m → ℝ) :=
    fun x r ↦ (f (projStiefelOne d x)).val (r, default)
  have hg_cont : ContinuousOn g (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    continuousOn_pi.mpr fun r ↦
      ((SignedSubsetRep.continuous_apply (r, (default : WalshIndex 1 1))).comp
        hf_cont).comp_continuousOn (continuousOn_projStiefelOne d)
  have hg_odd : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g (-x) = -g x := by
    intro x hx
    ext r
    have hcs : coordSign
        (SemidirectProduct.inl (Pi.mulSingle (0 : Fin 1) (Equiv.swap false true)) :
          HyperoctGroup 1) 0 = -1 := by
      simp [coordSign_def]
    have hsm := hf_eq
      (SemidirectProduct.inl (Pi.mulSingle 0 (Equiv.swap false true)))
      (projStiefelOne d x)
    have hval := congrArg (fun a : WalshRep m 1 1 ↦ a.val (r, default)) hsm
    have hperm : (default : WalshIndex 1 1).mapPerm
        (SemidirectProduct.inl (Pi.mulSingle (0 : Fin 1) (Equiv.swap false true)) :
          HyperoctGroup 1).right⁻¹ = default :=
      Subsingleton.elim _ _
    rw [← projStiefelOne_neg hx, SignedSubsetRep.smul_val] at hval
    change (f (projStiefelOne d (-x))).val (r, default) =
      (∏ i ∈ (default : WalshIndex 1 1).val, coordSign _ i) *
        (f (projStiefelOne d x)).val (r, (default : WalshIndex 1 1).mapPerm _) at hval
    rw [WalshIndex.val_eq_univ_one_one, Fin.prod_univ_one, hcs, hperm] at hval
    simpa only [g, Pi.neg_apply, neg_one_mul] using hval
  obtain ⟨x, _, hgx⟩ :=
    EuclideanSpace.exists_zero_of_continuousOn_odd_sphere (Nat.lt_succ_of_le hmd) hg_cont hg_odd
  refine ⟨projStiefelOne d x, ?_⟩
  ext ⟨r, I⟩
  simpa only [g, Subsingleton.elim I default, Pi.zero_apply, SignedSubsetRep.zero_val] using
    congrFun hgx r

/-- For `k = 1, n = 1, d = 1, m = 2`, `PaperLib.MvPolynomial.equipartitionPoly 1 1 ^ 2` belongs to
`PaperLib.MvPolynomial.musinIdeal 1 1`. -/
theorem equipartitionPoly_one_one_sq_mem_musinIdeal :
    PaperLib.MvPolynomial.equipartitionPoly 1 1 ^ 2 ∈ PaperLib.MvPolynomial.musinIdeal 1 1 := by
  have hpoly : PaperLib.MvPolynomial.equipartitionPoly 1 1 ^ 2 =
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) ^ (1 + 1 - 0) := by
    rw [PaperLib.MvPolynomial.equipartitionPoly_def, Finset.Icc_self, Finset.prod_singleton,
      PaperLib.MvPolynomial.subsetSumFactor_one, Fin.prod_univ_one]
  rw [hpoly, PaperLib.MvPolynomial.musinIdeal_def]
  exact Ideal.subset_span ⟨0, rfl⟩

/-- Sharpness at `k = 1, n = 1, d = 1, m = 2` under standard Lean axioms: there exists a
continuous, `HyperoctGroup 1`-equivariant, nowhere-zero map
`TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 1 → WalshRep 2 1 1`. -/
theorem exists_nowhereZero_fin_one_two :
    ∃ f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 1 → WalshRep 2 1 1,
      Continuous f ∧
      (∀ (g : HyperoctGroup 1) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 1),
        f (actStiefel g v) = g • f v) ∧
      ∀ v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 1, f v ≠ 0 := by
  refine ⟨fun v ↦ ⟨fun p ↦ v.1 0 p.1⟩, ?_, ?_, ?_⟩
  · rw [SignedSubsetRep.continuous_mk_iff]
    intro p
    exact (EuclideanSpace.proj p.1).continuous.comp
      ((continuous_apply 0).comp continuous_subtype_val)
  · intro g v
    ext ⟨r, I⟩
    simp only [SignedSubsetRep.smul_val, actStiefel_apply, Subsingleton.elim g.right⁻¹ 1,
      Equiv.Perm.coe_one, id_eq, PiLp.smul_apply, smul_eq_mul]
    change coordSign g 0 * v.1 0 r =
      (∏ i ∈ I.val, coordSign g i) * v.1 0 r
    rw [WalshIndex.val_eq_univ_one_one, Fin.prod_univ_one]
  · intro v hv
    have hv0 : v.1 0 = 0 := by
      ext r
      exact congrArg (fun a : WalshRep 2 1 1 ↦ a.val (r, default)) hv
    have hnorm := TauCeti.norm_eq_one_of_mem_stiefel v.2 0
    rw [hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm

/-- For `k = 2, n = 2, d = 2, m = 2`, `PaperLib.MvPolynomial.equipartitionPoly 2 2 ^ 2` belongs to
`PaperLib.MvPolynomial.musinIdeal 2 2`. -/
theorem equipartitionPoly_two_two_sq_mem_musinIdeal :
    PaperLib.MvPolynomial.equipartitionPoly 2 2 ^ 2 ∈ PaperLib.MvPolynomial.musinIdeal 2 2 := by
  have hfac : PaperLib.MvPolynomial.equipartitionPoly 2 2 =
      (MvPolynomial.X 0 * MvPolynomial.X 1) * PaperLib.MvPolynomial.subsetSumFactor 2 2 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [PaperLib.MvPolynomial.equipartitionPoly_def, hIcc, Finset.prod_pair (by decide),
      PaperLib.MvPolynomial.subsetSumFactor_one, Fin.prod_univ_two]
  have hmem : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) ^ 2 ∈
      PaperLib.MvPolynomial.musinIdeal 2 2 := by
    rw [PaperLib.MvPolynomial.musinIdeal_def]
    exact Ideal.subset_span ⟨1, rfl⟩
  have heq : PaperLib.MvPolynomial.equipartitionPoly 2 2 ^ 2 =
      (MvPolynomial.X (1 : Fin 2) ^ 2) *
        (MvPolynomial.X 0 ^ 2 * PaperLib.MvPolynomial.subsetSumFactor 2 2 ^ 2) := by
    rw [hfac]; ring
  rw [heq]
  exact Ideal.mul_mem_right _ (PaperLib.MvPolynomial.musinIdeal 2 2) hmem

/-- Sharpness at `k = 2, n = 2, d = 2, m = 2` under standard Lean axioms: there exists a
continuous, `HyperoctGroup 2`-equivariant, nowhere-zero map
`TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 → WalshRep 2 2 2`. -/
theorem exists_nowhereZero_fin_two_two :
    ∃ f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 → WalshRep 2 2 2,
      Continuous f ∧
      (∀ (g : HyperoctGroup 2) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2),
        f (actStiefel g v) = g • f v) ∧
      ∀ v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2, f v ≠ 0 := by
  let f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 → WalshRep 2 2 2 :=
    fun v ↦ ⟨fun p ↦ if p.2.val.card = 1 then ∑ i ∈ p.2.val, v.1 i p.1.castSucc else 0⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [SignedSubsetRep.continuous_mk_iff]
    intro ⟨r, I⟩
    by_cases hcard : I.val.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      simp only [hi₀, Finset.card_singleton, ↓reduceIte, Finset.sum_singleton]
      exact (EuclideanSpace.proj r.castSucc).continuous.comp
        ((continuous_apply i₀).comp continuous_subtype_val)
    · simp only [hcard, ↓reduceIte]
      exact continuous_const
  · intro g v
    ext ⟨r, I⟩
    simp only [f, SignedSubsetRep.smul_val]
    change (if I.val.card = 1 then ∑ i ∈ I.val, (actStiefel g v).1 i r.castSucc else 0) =
      (∏ i ∈ I.val, coordSign g i) *
        (if (I.mapPerm g.right⁻¹).val.card = 1 then
          ∑ i ∈ (I.mapPerm g.right⁻¹).val, v.1 i r.castSucc else 0)
    simp only [WalshIndex.mapPerm_val, Finset.card_map]
    by_cases hcard : I.val.card = 1
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
      simp only [hi₀, Finset.card_singleton, ↓reduceIte, Finset.sum_singleton,
        Finset.prod_singleton, Finset.map_singleton, Equiv.coe_toEmbedding, actStiefel_apply,
        PiLp.smul_apply, smul_eq_mul]
    · simp only [hcard, ↓reduceIte, mul_zero]
  · intro v hv
    let I₀ : WalshIndex 2 2 := ⟨{0}, by simp, by simp⟩
    let I₁ : WalshIndex 2 2 := ⟨{1}, by simp, by simp⟩
    have h00 : v.1 0 0 = 0 := by simpa [f, I₀] using congrArg (fun a ↦ a.val (0, I₀)) hv
    have h01 : v.1 0 1 = 0 := by simpa [f, I₀] using congrArg (fun a ↦ a.val (1, I₀)) hv
    have h10 : v.1 1 0 = 0 := by simpa [f, I₁] using congrArg (fun a ↦ a.val (0, I₁)) hv
    have h11 : v.1 1 1 = 0 := by simpa [f, I₁] using congrArg (fun a ↦ a.val (1, I₁)) hv
    have horth := TauCeti.mem_stiefel_iff.mp v.2
    have hn0 : ‖v.1 0‖ ^ 2 = 1 := by rw [horth.1 0, one_pow]
    have hn1 : ‖v.1 1‖ ^ 2 = 1 := by rw [horth.1 1, one_pow]
    have hin : inner ℝ (v.1 0) (v.1 1) = 0 := horth.2 (by decide : (0 : Fin 2) ≠ 1)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h00, h01] at hn0
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h10, h11] at hn1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hin
    simp only [Pi.star_apply, star_trivial, h00, h01, h10, h11, mul_zero, zero_add] at hin
    nlinarith

/-- One-dimensional real `HyperoctGroup 2`-representation on which `g` acts by
`coordSign g 0 * coordSign g 1 * (Equiv.Perm.sign g.right : ℝ)`. Its base-subgroup weights agree
with `SubsetSignRep 2 2`, while transposing the two frame vectors negates the scalar. -/
@[ext]
structure DetSignPair2 where
  /-- Underlying real scalar coordinate. -/
  val : ℝ

namespace DetSignPair2

/-- Injectivity of `DetSignPair2.val`. -/
theorem val_injective : Function.Injective DetSignPair2.val := fun _ _ h ↦ DetSignPair2.ext h

instance instZero : Zero DetSignPair2 := ⟨⟨0⟩⟩

instance instAdd : Add DetSignPair2 := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

instance instNeg : Neg DetSignPair2 := ⟨fun a ↦ ⟨-a.val⟩⟩

instance instSub : Sub DetSignPair2 := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

instance instSMulNat : SMul ℕ DetSignPair2 := ⟨fun c a ↦ ⟨c • a.val⟩⟩

instance instSMulInt : SMul ℤ DetSignPair2 := ⟨fun c a ↦ ⟨c • a.val⟩⟩

instance instSMulReal : SMul ℝ DetSignPair2 := ⟨fun c a ↦ ⟨c • a.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : DetSignPair2).val = 0 := (rfl)

@[simp, grind =] theorem add_val (a b : DetSignPair2) : (a + b).val = a.val + b.val := (rfl)

@[simp, grind =] theorem neg_val (a : DetSignPair2) : (-a).val = -a.val := (rfl)

@[simp, grind =] theorem sub_val (a b : DetSignPair2) : (a - b).val = a.val - b.val := (rfl)

@[simp, grind =] theorem real_smul_val (c : ℝ) (a : DetSignPair2) : (c • a).val = c * a.val := (rfl)

instance instAddCommGroup : AddCommGroup DetSignPair2 :=
  val_injective.addCommGroup DetSignPair2.val
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ DetSignPair2 :=
  val_injective.module ℝ
    { toFun := DetSignPair2.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `DetSignPair2` with `Unit → ℝ`. -/
def linearEquivFun : DetSignPair2 ≃ₗ[ℝ] (Unit → ℝ) where
  toFun a _ := a.val
  invFun f := ⟨f ()⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ DetSignPair2 :=
  linearEquivFun.symm.finiteDimensional

instance instTopologicalSpace : TopologicalSpace DetSignPair2 :=
  TopologicalSpace.induced DetSignPair2.val inferInstance

/-- `DetSignPair2.val` is continuous. -/
@[fun_prop] theorem continuous_val : Continuous DetSignPair2.val := continuous_induced_dom

/-- Constructor continuity criterion for `DetSignPair2`. -/
theorem continuous_mk_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} :
    Continuous (fun x ↦ (⟨f x⟩ : DetSignPair2)) ↔ Continuous f :=
  Topology.IsInducing.continuous_iff (⟨rfl⟩ : Topology.IsInducing DetSignPair2.val)

instance instT2Space : T2Space DetSignPair2 :=
  T2Space.of_injective_continuous val_injective continuous_val

instance instIsTopologicalAddGroup : IsTopologicalAddGroup DetSignPair2 where
  continuous_add := continuous_mk_iff.mpr (continuous_val.fst'.add continuous_val.snd')
  continuous_neg := continuous_mk_iff.mpr continuous_val.neg

instance instContinuousSMulReal : ContinuousSMul ℝ DetSignPair2 where
  continuous_smul := continuous_mk_iff.mpr (continuous_fst.mul (continuous_val.comp continuous_snd))

private lemma pairCharacter_mul (g h : HyperoctGroup 2) :
    coordSign (g * h) 0 * coordSign (g * h) 1 * ((Equiv.Perm.sign (g * h).right : ℤ) : ℝ) =
      (coordSign g 0 * coordSign g 1 * ((Equiv.Perm.sign g.right : ℤ) : ℝ)) *
        (coordSign h 0 * coordSign h 1 * ((Equiv.Perm.sign h.right : ℤ) : ℝ)) := by
  have hprod : coordSign h (g.right⁻¹ 0) * coordSign h (g.right⁻¹ 1) =
      coordSign h 0 * coordSign h 1 := by
    simpa only [Fin.prod_univ_two] using Equiv.prod_comp g.right⁻¹ (coordSign h)
  simp only [coordSign_mul, SemidirectProduct.mul_right, map_mul, Units.val_mul, Int.cast_mul]
  calc (coordSign g 0 * coordSign h (g.right⁻¹ 0)) * (coordSign g 1 * coordSign h (g.right⁻¹ 1)) *
        (((Equiv.Perm.sign g.right : ℤ) : ℝ) * ((Equiv.Perm.sign h.right : ℤ) : ℝ))
      = (coordSign g 0 * coordSign g 1) * (coordSign h (g.right⁻¹ 0) * coordSign h (g.right⁻¹ 1)) *
          (((Equiv.Perm.sign g.right : ℤ) : ℝ) * ((Equiv.Perm.sign h.right : ℤ) : ℝ)) := by ring
    _ = (coordSign g 0 * coordSign g 1 * ((Equiv.Perm.sign g.right : ℤ) : ℝ)) *
          (coordSign h 0 * coordSign h 1 * ((Equiv.Perm.sign h.right : ℤ) : ℝ)) := by
        rw [hprod]; ring

instance instSMulHyperoctahedral : SMul (HyperoctGroup 2) DetSignPair2 where
  smul g a := ⟨coordSign g 0 * coordSign g 1 * ((Equiv.Perm.sign g.right : ℤ) : ℝ) * a.val⟩

/-- Scalar multiplication formula for `HyperoctGroup 2` acting on `DetSignPair2`. -/
@[simp, grind =] theorem smul_val (g : HyperoctGroup 2) (a : DetSignPair2) :
    (g • a).val = coordSign g 0 * coordSign g 1 * ((Equiv.Perm.sign g.right : ℤ) : ℝ) * a.val :=
  (rfl)

instance instDistribMulActionHyperoctahedral :
    DistribMulAction (HyperoctGroup 2) DetSignPair2 where
  one_smul a := DetSignPair2.ext (by simp [smul_val])
  mul_smul g h a := DetSignPair2.ext (by
    simp only [smul_val]
    rw [pairCharacter_mul, mul_assoc])
  smul_zero _g := DetSignPair2.ext (by simp [smul_val])
  smul_add g a b := DetSignPair2.ext (by simp [smul_val, mul_add])

instance instContinuousConstSMulHyperoctahedral :
    ContinuousConstSMul (HyperoctGroup 2) DetSignPair2 where
  continuous_const_smul _g := continuous_mk_iff.mpr (continuous_const.mul continuous_val)

instance instSMulCommClassRealHyperoctahedral :
    SMulCommClass ℝ (HyperoctGroup 2) DetSignPair2 where
  smul_comm c g a := DetSignPair2.ext (by simp only [real_smul_val, smul_val]; ring)

end DetSignPair2

/-- Weight multiplicity of `DetSignPair2` is `1` at `Finset.univ` and `0` elsewhere. -/
theorem weightMult_detSignPair2 (I : Finset (Fin 2)) :
    weightMult 2 DetSignPair2 I = if I = Finset.univ then 1 else 0 := by
  have hflip : ∀ (i : Fin 2) (a : DetSignPair2),
      (SemidirectProduct.inl (Pi.mulSingle i (Equiv.swap false true)) : HyperoctGroup 2) • a =
        (-1 : ℝ) • a := by
    intro i a
    ext
    fin_cases i <;> simp [DetSignPair2.smul_val, coordSign_def]
  rw [weightMult_def]
  by_cases hI : I = Finset.univ
  · subst hI
    have htop : weightSubmodule 2 DetSignPair2 Finset.univ = ⊤ :=
      Submodule.eq_top_iff'.mpr fun a ↦ mem_weightSubmodule_iff.mpr fun i ↦ by
        simp [hflip i a]
    rw [htop, finrank_top ℝ DetSignPair2, DetSignPair2.linearEquivFun.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
    simp
  · have hbot : weightSubmodule 2 DetSignPair2 I = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun a ha ↦ by
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ∉ I := by
          by_contra h
          push Not at h
          exact hI (Finset.eq_univ_iff_forall.mpr h)
        have h1 := mem_weightSubmodule_iff.mp ha i
        rw [hflip i a, ite_eq_right_iff.mpr fun h ↦ absurd h hi, one_smul] at h1
        have hv := congrArg DetSignPair2.val h1
        simp only [DetSignPair2.real_smul_val] at hv
        have ha0 : a.val = 0 := by linarith
        exact DetSignPair2.ext ha0
    rw [hbot, finrank_bot ℝ DetSignPair2]
    simp [hI]

/-- The Euler polynomial of `DetSignPair2` equals `X 0 + X 1`, matching `SubsetSignRep 2 2`. -/
theorem hyperoctEulerPoly_detSignPair2 :
    hyperoctEulerPoly 2 DetSignPair2 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [hyperoctEulerPoly_def]
  simp_rw [weightMult_detSignPair2]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset (Fin 2)))]
  simp [Fin.sum_univ_two]

/-- The Euler polynomial of `SubsetSignRep 2 1 × DetSignPair2` equals
`X 0 * X 1 * (X 0 + X 1)`. -/
theorem hyperoctEulerPoly_prod_subsetSign_detSignPair2 :
    hyperoctEulerPoly 2 (SubsetSignRep 2 1 × DetSignPair2) =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [hyperoctEulerPoly_prod, hyperoctEulerPoly_subsetSignRep,
    PaperLib.MvPolynomial.subsetSumFactor_one, Fin.prod_univ_two, hyperoctEulerPoly_detSignPair2]

/-- The symmetric Euler polynomial of `SubsetSignRep 2 1` lies outside `borelIdeal 3 2`. -/
theorem notMem_borelIdeal_subsetSign_two_one :
    (MvPolynomial.esymmAlgEquiv (Fin 2) (ZMod 2) (Fintype.card_fin 2)).symm
        ⟨hyperoctEulerPoly 2 (SubsetSignRep 2 1),
          isSymmetric_hyperoctEulerPoly 2 (SubsetSignRep 2 1)⟩ ∉
      AlgebraicTopology.borelIdeal 3 2 := by
  have hes : (MvPolynomial.esymm (Fin 2) (ZMod 2) 2 : MvPolynomial (Fin 2) (ZMod 2)) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [MvPolynomial.esymm, show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by
      decide, Finset.sum_singleton, Fin.prod_univ_two]
  have hpoly : hyperoctEulerPoly 2 (SubsetSignRep 2 1) = MvPolynomial.esymm (Fin 2) (ZMod 2) 2 := by
    rw [hes, hyperoctEulerPoly_subsetSignRep, PaperLib.MvPolynomial.subsetSumFactor_one,
      Fin.prod_univ_two]
  have hsym : (MvPolynomial.esymmAlgEquiv (Fin 2) (ZMod 2) (Fintype.card_fin 2)).symm
      ⟨hyperoctEulerPoly 2 (SubsetSignRep 2 1),
        isSymmetric_hyperoctEulerPoly 2 (SubsetSignRep 2 1)⟩ = MvPolynomial.X 1 := by
    simpa [hpoly] using MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin 2) (R := ZMod 2)
      (Fintype.card_fin 2) (1 : Fin 2)
  rw [hsym]
  let φ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 1) (ZMod 2) :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2]
  have hd1 : AlgebraicTopology.dualSWPoly 2 1 = MvPolynomial.X 0 := by
    rw [AlgebraicTopology.dualSWPoly_succ, Fin.sum_univ_two]; simp
  have hd2 : AlgebraicTopology.dualSWPoly 2 2 = MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 := by
    rw [AlgebraicTopology.dualSWPoly_succ, Fin.sum_univ_two]; simp [hd1, sq]
  have hd3 : AlgebraicTopology.dualSWPoly 2 3 =
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) +
        MvPolynomial.X 1 * MvPolynomial.X 0 := by
    rw [AlgebraicTopology.dualSWPoly_succ, Fin.sum_univ_two]; simp [hd1, hd2]
  have hle : AlgebraicTopology.borelIdeal 3 2 ≤
      Ideal.comap φ.toRingHom
        (Ideal.span {(MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) (ZMod 2))}) := by
    rw [AlgebraicTopology.borelIdeal_def, AlgebraicTopology.borelIdealOfCodim_def, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    fin_cases j
    · rw [show 3 - 2 + 1 + 0 = 2 by rfl, hd2]
      simp [φ, CharTwo.add_self_eq_zero]
    · rw [show 3 - 2 + 1 + 1 = 3 by rfl, hd3]
      have hφ3 : φ (MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) +
          MvPolynomial.X 1 * MvPolynomial.X 0) = MvPolynomial.X 0 ^ 3 := by
        simp only [φ, map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, CharTwo.add_self_eq_zero, mul_zero, zero_add]
        ring
      rw [hφ3]
      exact Ideal.subset_span rfl
  intro hmem
  have hdiv : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) ^ 3 ∣
      φ (MvPolynomial.X 1) := Ideal.mem_span_singleton.mp (hle hmem)
  simp only [φ, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hdiv
  rcases hdiv with ⟨q, hq⟩
  have hq' : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) ^ 2 * 1 =
      MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 * q) := by
    rw [mul_one, ← mul_assoc, ← pow_succ, hq]
  have hc := mul_left_cancel₀ (pow_ne_zero 2 (MvPolynomial.X_ne_zero (0 : Fin 1))) hq'
  have h0 := congrArg MvPolynomial.constantCoeff hc
  simp at h0

/-- Hypothesis-sharpness witness under standard Lean axioms showing `SubsetSignRep k 2` cannot be
replaced by the sign-twisted `DetSignPair2` (nor omitted without preserving its $S_k$-trivial
pair-sign action): even though `hyperoctEulerPoly 2 (SubsetSignRep 2 1) ∉ borelIdeal 3 2`, there
exists a continuous `HyperoctGroup 2`-equivariant nowhere-zero map
`TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 → SubsetSignRep 2 1 × DetSignPair2`. -/
theorem exists_nowhereZero_detPair_fin_two :
    ∃ f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 → SubsetSignRep 2 1 × DetSignPair2,
      Continuous f ∧
      (∀ (g : HyperoctGroup 2) (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2),
        f (actStiefel g v) = (g • (f v).1, g • (f v).2)) ∧
      ∀ v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2, f v ≠ 0 := by
  let f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 → SubsetSignRep 2 1 × DetSignPair2 :=
    fun v ↦ (⟨fun I ↦ ∑ i ∈ I.1, v.1 i 0⟩,
      ⟨crossProduct (WithLp.ofLp (v.1 0)) (WithLp.ofLp (v.1 1)) 0⟩)
  refine ⟨f, ?_, ?_, ?_⟩
  · refine (SignedSubsetRep.continuous_mk_iff.mpr fun I ↦ ?_).prodMk
      (DetSignPair2.continuous_mk_iff.mpr ?_)
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp I.2
      simp only [hi₀, Finset.sum_singleton]
      exact (EuclideanSpace.proj 0).continuous.comp
        ((continuous_apply i₀).comp continuous_subtype_val)
    · simp only [cross_apply, Matrix.cons_val_zero]
      have hcoord : ∀ (i : Fin 2) (j : Fin 3),
          Continuous (fun v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦ v.1 i j) :=
        fun i j ↦ (EuclideanSpace.proj j).continuous.comp
          ((continuous_apply i).comp continuous_subtype_val)
      exact ((hcoord 0 1).mul (hcoord 1 2)).sub ((hcoord 0 2).mul (hcoord 1 1))
  · intro g v
    refine Prod.ext (SignedSubsetRep.ext (funext fun I ↦ ?_)) (DetSignPair2.ext ?_)
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp I.2
      rw [SignedSubsetRep.smul_val]
      change ∑ i ∈ I.1, (actStiefel g v).1 i 0 =
        (∏ i ∈ I.1, coordSign g i) * ∑ i ∈ I.1.map g.right⁻¹.toEmbedding, v.1 i 0
      simp only [hi₀, Finset.sum_singleton, Finset.prod_singleton, Finset.map_singleton,
        Equiv.coe_toEmbedding, actStiefel_apply, PiLp.smul_apply, smul_eq_mul]
    · simp only [f, DetSignPair2.smul_val, cross_apply, Matrix.cons_val_zero]
      change (actStiefel g v).1 0 1 * (actStiefel g v).1 1 2 -
          (actStiefel g v).1 0 2 * (actStiefel g v).1 1 1 =
        coordSign g 0 * coordSign g 1 * ((Equiv.Perm.sign g.right : ℤ) : ℝ) *
          (v.1 0 1 * v.1 1 2 - v.1 0 2 * v.1 1 1)
      have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
      rcases hperm g.right with hg | hg
      · simp only [actStiefel_apply, hg, inv_one, Equiv.Perm.coe_one, id_eq, PiLp.smul_apply,
          smul_eq_mul, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one]
        ring
      · have hsw0 : (Equiv.swap (0 : Fin 2) 1)⁻¹ 0 = 1 := by decide
        have hsw1 : (Equiv.swap (0 : Fin 2) 1)⁻¹ 1 = 0 := by decide
        simp only [actStiefel_apply, hg, hsw0, hsw1, PiLp.smul_apply, smul_eq_mul,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one]
        ring
  · intro v hv
    let I₀ : {I : Finset (Fin 2) // I.card = 1} := ⟨{0}, by simp⟩
    let I₁ : {I : Finset (Fin 2) // I.card = 1} := ⟨{1}, by simp⟩
    have h00 : v.1 0 0 = 0 := by simpa [f, I₀] using congrArg (fun p ↦ p.1.val I₀) hv
    have h10 : v.1 1 0 = 0 := by simpa [f, I₁] using congrArg (fun p ↦ p.1.val I₁) hv
    have hcr : v.1 0 1 * v.1 1 2 - v.1 0 2 * v.1 1 1 = 0 := by
      simpa [f, cross_apply] using congrArg (fun p ↦ p.2.val) hv
    obtain ⟨hn0, hn1, hin⟩ := TauCeti.mem_stiefel_two_euclideanSpace_iff.mp v.2
    rw [dotProduct, Fin.sum_univ_three] at hn0 hn1 hin
    simp only [h00, h10, mul_zero, zero_add] at hn0 hn1 hin
    nlinarith

end Hyperoctahedral
