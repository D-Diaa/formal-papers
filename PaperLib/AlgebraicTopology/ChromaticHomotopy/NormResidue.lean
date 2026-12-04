module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import PaperLib.Meta.Megatheorem
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.FieldTheory.GaloisCohomology.Steinberg
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Assoc
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-!
# Norm Residue Isomorphism Theorem (Bloch–Kato Conjecture) and the Galois Symbol

For a field $F$ and $m \in \mathbb{N}$ invertible in $F$, the **Tate-twisted roots-of-unity Galois
module** $\mu_m^{\otimes n}$ (`PaperLib.MilnorKTheory.TateTwist F m n`) is the $n$-th tensor power
over $\mathbb{Z}/m\mathbb{Z}$ of the smooth discrete $G_F$-module $\mu_m(F^{\mathrm{s}})$
(`TauCeti.KummerCoeff F m`). Tensor multiplication pairings endow the graded Galois cohomology ring
$H_{\mathrm{cont}}^*(G_F, \mu_m^{\otimes *}) = \bigoplus_n H_{\mathrm{cont}}^n(G_F,
\mu_m^{\otimes n})$ (`PaperLib.MilnorKTheory.GaloisCohomologyRing F m`) with a graded ring
structure via the Alexander–Whitney cup product. By Tate's Steinberg relation, the degree-$1$
Kummer map extends to a graded $\mathbb{Z}$-algebra homomorphism
`PaperLib.MilnorKTheory.galoisSymbolAlgebra`, whose degree-$n$ component descends modulo $m$ to the
canonical **Galois symbol** (norm residue homomorphism)
$$h_{F, m, n} : K_n^{\mathrm{M}}(F) / m K_n^{\mathrm{M}}(F) \longrightarrow
  H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$$
(`PaperLib.MilnorKTheory.galoisSymbol`).

We register the **norm residue isomorphism theorem** (Bloch–Kato conjecture; Voevodsky 2011, Rost)
as the canonical megatheorem `PaperLib.MilnorKTheory.norm_residue_bijective`, deduce its principal
corollaries (Merkurjev–Suslin, the Milnor conjecture, kernel identification, and finite-field
vanishing), and prove under standard Lean axioms the $n = 0, 1$ base cases and sharpness
counterexamples whenever
$m$ is not invertible in $F$ ($\mathrm{char}\,F = p \mid m$ over $\mathbb{F}_p(t)$ and $m = 0$ over
$\mathbb{Q}$).

## Main declarations

- Mod-$m$ Milnor $K$-theory: `nsmulSubgroup`, `MilnorKGroupMod`, `toMilnorKGroupMod`,
  `milnorKGroupModZeroAddEquiv`, `milnorKGroupModOneAddEquiv`.
- Tate twists & Galois symbol: `TateTwist`, `tateTwistRep`, `tateTwistZeroAddEquiv`,
  `tateTwistOneAddEquiv`, `tateTwistOneIso`, `tateTwistMulPairing`, `GaloisCohomologyRing`,
  `galoisSymbolDegOne`, `galoisSymbolAlgebra`, `galoisSymbolUnmod`, `galoisSymbol`.
- Megatheorem & corollaries: `norm_residue_bijective` (`megatheorem`), `normResidueAddEquiv`,
  `normResidueAddEquiv_apply`, `galoisSymbol_injective`, `galoisSymbol_surjective`,
  `galoisSymbolUnmod_surjective`, `ker_galoisSymbolUnmod`, `galoisSymbolUnmod_eq_zero_iff`,
  `merkurjev_suslin_bijective`, `merkurjevSuslinAddEquiv`, `merkurjevSuslinAddEquiv_apply`,
  `milnor_conjecture_bijective`, `milnorConjectureAddEquiv`, `milnorConjectureAddEquiv_apply`,
  `subsingleton_continuousCohomology_tateTwist_of_finite` (`@[megatheorem_corollary]`).
- Base cases (under standard Lean axioms) & sharpness: `galoisSymbol_zero_bijective`,
  `galoisSymbol_one_bijective`,
  `not_isUnit_prime_ratFunc`, `subsingleton_continuousCohomology_one_tateTwist_charP`,
  `nontrivial_milnorKGroupMod_one_ratFunc_charP`,
  `not_exists_bijective_milnorKGroupMod_ratFunc_charP`,
  `subsingleton_continuousCohomology_one_tateTwist_zero`, `nontrivial_milnorKGroupMod_one_rat_zero`,
  `not_exists_bijective_milnorKGroupMod_rat_zero`.
-/

public section

open CategoryTheory
open TauCeti (AbsoluteGaloisGroup)
open MilnorKTheory
open scoped DirectSum TensorProduct

universe u

namespace PaperLib.MilnorKTheory

/-! ### Mod-$m$ Milnor $K$-Groups -/

section MilnorKGroupMod

variable (F : Type u) [CommRing F]

/-- The subgroup $m \cdot K_n^{\mathrm{M}}(F)$ of $m$-multiples in $K_n^{\mathrm{M}}(F)$. -/
noncomputable def nsmulSubgroup (n m : ℕ) : AddSubgroup (MilnorKGroup F n) :=
  (nsmulAddMonoidHom m : MilnorKGroup F n →+ MilnorKGroup F n).range

/-- Unfolding lemma for `PaperLib.MilnorKTheory.nsmulSubgroup`. -/
theorem nsmulSubgroup_def (n m : ℕ) :
    nsmulSubgroup F n m = (nsmulAddMonoidHom m : MilnorKGroup F n →+ MilnorKGroup F n).range := by
  rfl

/-- Membership characterization for `nsmulSubgroup`: $x \in m \cdot K_n^{\mathrm{M}}(F)$ iff
$x = m \cdot y$ for some $y \in K_n^{\mathrm{M}}(F)$. -/
@[grind =] theorem mem_nsmulSubgroup_iff {n m : ℕ} {x : MilnorKGroup F n} :
    x ∈ nsmulSubgroup F n m ↔ ∃ y : MilnorKGroup F n, m • y = x := by rfl

/-- The mod-$m$ Milnor $K$-group $K_n^{\mathrm{M}}(F) / m K_n^{\mathrm{M}}(F)$. -/
abbrev MilnorKGroupMod (n m : ℕ) : Type u := MilnorKGroup F n ⧸ nsmulSubgroup F n m

/-- The canonical quotient homomorphism $K_n^{\mathrm{M}}(F) \to K_n^{\mathrm{M}}(F) / m$. -/
noncomputable def toMilnorKGroupMod (n m : ℕ) : MilnorKGroup F n →+ MilnorKGroupMod F n m :=
  QuotientAddGroup.mk' (nsmulSubgroup F n m)

/-- Unfolding lemma for `PaperLib.MilnorKTheory.toMilnorKGroupMod`. -/
theorem toMilnorKGroupMod_def (n m : ℕ) :
    toMilnorKGroupMod F n m = QuotientAddGroup.mk' (nsmulSubgroup F n m) := by rfl

/-- Pointwise evaluation of `toMilnorKGroupMod F n m` as a quotient class. -/
theorem toMilnorKGroupMod_eq_mk (n m : ℕ) (x : MilnorKGroup F n) :
    toMilnorKGroupMod F n m x = QuotientAddGroup.mk x := by rfl

/-- Surjectivity of `toMilnorKGroupMod F n m`. -/
theorem toMilnorKGroupMod_surjective (n m : ℕ) : Function.Surjective (toMilnorKGroupMod F n m) :=
  QuotientAddGroup.mk'_surjective _

/-- An element $x \in K_n^{\mathrm{M}}(F)$ vanishes in $K_n^{\mathrm{M}}(F) / m$ iff it is an
$m$-multiple in $K_n^{\mathrm{M}}(F)$. -/
@[grind =] theorem toMilnorKGroupMod_eq_zero_iff {n m : ℕ} (x : MilnorKGroup F n) :
    toMilnorKGroupMod F n m x = 0 ↔ ∃ y : MilnorKGroup F n, m • y = x := by
  rw [toMilnorKGroupMod_eq_mk, QuotientAddGroup.eq_zero_iff, mem_nsmulSubgroup_iff]

/-- Every $m$-multiple vanishes under `toMilnorKGroupMod F n m`. -/
theorem toMilnorKGroupMod_nsmul (n m : ℕ) (x : MilnorKGroup F n) :
    toMilnorKGroupMod F n m (m • x) = 0 := (toMilnorKGroupMod_eq_zero_iff F (m • x)).mpr ⟨x, rfl⟩

/-- Every element of $K_n^{\mathrm{M}}(F) / m K_n^{\mathrm{M}}(F)$ is killed by $m$. -/
@[simp, grind =] theorem nsmul_milnorKGroupMod_eq_zero (n m : ℕ) (x : MilnorKGroupMod F n m) :
    m • x = 0 := by
  obtain ⟨y, rfl⟩ := toMilnorKGroupMod_surjective F n m x; rw [← map_nsmul, toMilnorKGroupMod_nsmul]

private theorem symbol₁_pow {R : Type*} [CommRing R] (u : Rˣ) (m : ℕ) :
    symbol₁ (u ^ m) = m • symbol₁ u := by
  ext; rw [coe_symbol₁, ofUnit_pow, AddSubmonoidClass.coe_nsmul, coe_symbol₁]

private noncomputable def modZeroHom (m : ℕ) : MilnorKGroup F 0 →+ ZMod m :=
  (Int.castAddHom (ZMod m)).comp (degreeZeroAddEquiv F).toAddMonoidHom

/-- Canonical additive equivalence $K_0^{\mathrm{M}}(F) / m \simeq_+ \mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def milnorKGroupModZeroAddEquiv (m : ℕ) : MilnorKGroupMod F 0 m ≃+ ZMod m :=
  QuotientAddGroup.liftEquiv (nsmulSubgroup F 0 m) (φ := modZeroHom F m)
    (fun z ↦ by
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨(degreeZeroAddEquiv F).symm k, by
        change ((degreeZeroAddEquiv F ((degreeZeroAddEquiv F).symm k) : ℤ) : ZMod m) = _
        rw [AddEquiv.apply_symm_apply]⟩)
    (by
      ext x; rw [mem_nsmulSubgroup_iff, AddMonoidHom.mem_ker]
      change (∃ y : MilnorKGroup F 0, m • y = x) ↔ ((degreeZeroAddEquiv F x : ℤ) : ZMod m) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨degreeZeroAddEquiv F y, ?_⟩, fun ⟨k, hk⟩ ↦
        ⟨(degreeZeroAddEquiv F).symm k, (degreeZeroAddEquiv F).injective ?_⟩⟩
      · rw [← hy, ← AddEquiv.coe_toAddMonoidHom, AddMonoidHom.map_nsmul, nsmul_eq_mul]
      · rw [← AddEquiv.coe_toAddMonoidHom, AddMonoidHom.map_nsmul, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.apply_symm_apply, nsmul_eq_mul, ← hk])

/-- Evaluation of `milnorKGroupModZeroAddEquiv F m` on the mod-$m$ class of
$x \in K_0^{\mathrm{M}}(F)$. -/
@[simp, grind =] theorem milnorKGroupModZeroAddEquiv_mk (m : ℕ) (x : MilnorKGroup F 0) :
    milnorKGroupModZeroAddEquiv F m (toMilnorKGroupMod F 0 m x) =
      ((degreeZeroAddEquiv F x : ℤ) : ZMod m) :=
  QuotientAddGroup.liftEquiv_coe (nsmulSubgroup F 0 m) _ _ x

private noncomputable def modOneHom (m : ℕ) :
    MilnorKGroup F 1 →+ Additive (TauCeti.powerClassQuotient Fˣ m) :=
  (TauCeti.powerClassHom Fˣ m).toAdditive.comp (degreeOneAddEquiv F).symm.toAddMonoidHom

/-- Canonical additive equivalence $K_1^{\mathrm{M}}(F) / m \simeq_+
\mathrm{Additive}(F^\times / (F^\times)^m)$. -/
noncomputable def milnorKGroupModOneAddEquiv (m : ℕ) :
    MilnorKGroupMod F 1 m ≃+ Additive (TauCeti.powerClassQuotient Fˣ m) :=
  QuotientAddGroup.liftEquiv (nsmulSubgroup F 1 m) (φ := modOneHom F m)
    (fun z ↦ by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
      refine ⟨symbol₁ u, Additive.toMul.injective ?_⟩
      change TauCeti.powerClassHom Fˣ m (Additive.toMul ((degreeOneAddEquiv F).symm (symbol₁ u))) =
        Additive.toMul z
      rw [degreeOneAddEquiv_symm_symbol₁, toMul_ofMul, TauCeti.powerClassHom_apply, hu])
    (by
      ext x; obtain ⟨u, rfl⟩ := (degreeOneAddEquiv F).surjective x
      rw [mem_nsmulSubgroup_iff, AddMonoidHom.mem_ker]
      have hker : modOneHom F m (degreeOneAddEquiv F u) = 0 ↔
          ∃ v : Fˣ, v ^ m = Additive.toMul u := by
        change Additive.ofMul (TauCeti.powerClassHom Fˣ m
          (Additive.toMul ((degreeOneAddEquiv F).symm (degreeOneAddEquiv F u)))) = 0 ↔ _
        rw [AddEquiv.symm_apply_apply, ofMul_eq_zero, TauCeti.powerClassHom_apply,
          QuotientGroup.eq_one_iff, TauCeti.mem_powerSubgroup_iff]
      rw [hker]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨symbol₁ v, by
        rw [degreeOneAddEquiv_apply, ← hv, symbol₁_pow]⟩⟩
      obtain ⟨w, rfl⟩ := (degreeOneAddEquiv F).surjective y
      rw [degreeOneAddEquiv_apply, degreeOneAddEquiv_apply, ← symbol₁_pow] at hy
      have h' := congrArg (degreeOneAddEquiv F).symm hy
      rw [degreeOneAddEquiv_symm_symbol₁, degreeOneAddEquiv_symm_symbol₁] at h'
      exact ⟨Additive.toMul w, Additive.ofMul.injective h'⟩)

/-- Evaluation of `milnorKGroupModOneAddEquiv F m` on the mod-$m$ class of $\{u\}$. -/
@[simp, grind =] theorem milnorKGroupModOneAddEquiv_symbol₁ (m : ℕ) (u : Fˣ) :
    milnorKGroupModOneAddEquiv F m (toMilnorKGroupMod F 1 m (symbol₁ u)) =
      Additive.ofMul (QuotientGroup.mk u) := by
  refine (QuotientAddGroup.liftEquiv_coe (nsmulSubgroup F 1 m) _ _ (symbol₁ u)).trans ?_
  change Additive.ofMul (TauCeti.powerClassHom Fˣ m
    (Additive.toMul ((degreeOneAddEquiv F).symm (symbol₁ u)))) = _
  rw [degreeOneAddEquiv_symm_symbol₁, toMul_ofMul, TauCeti.powerClassHom_apply]

end MilnorKGroupMod

/-! ### Tate-Twisted Roots-of-Unity Galois Modules $\mu_m^{\otimes n}$ -/

section TateTwist

variable (F : Type u) [Field F]

/-- The $n$-th **Tate twist** $\mu_m^{\otimes n} = \bigotimes_{\mathbb{Z}/m\mathbb{Z}}^n
\mu_m(F^{\mathrm{s}})$ of the roots-of-unity Galois module of a field $F$. -/
abbrev TateTwist (m n : ℕ) : Type u := TensorPower (ZMod m) n (TauCeti.KummerCoeff F m)

/-- Discrete topology on the Tate-twisted Galois module $\mu_m^{\otimes n}$. -/
instance instTopologicalSpaceTateTwist (m n : ℕ) : TopologicalSpace (TateTwist F m n) := ⊥

/-- Discreteness witness for `TateTwist F m n`. -/
instance instDiscreteTopologyTateTwist (m n : ℕ) : DiscreteTopology (TateTwist F m n) := ⟨rfl⟩

/-- The diagonal $G_F$-action on $\mu_m^{\otimes n}$ acting on pure tensors componentwise. -/
noncomputable instance instDistribMulActionTateTwist (m n : ℕ) :
    DistribMulAction (AbsoluteGaloisGroup F) (TateTwist F m n) :=
  let act (g : AbsoluteGaloisGroup F) :
      TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m :=
    ({ toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g } :
      TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toZModLinearMap (n := m)
  let hom : AbsoluteGaloisGroup F →* (TateTwist F m n →ₗ[ZMod m] TateTwist F m n) :=
    { toFun g := PiTensorProduct.map (fun _ : Fin n ↦ act g)
      map_one' := by
        have h1 : act 1 = 1 := LinearMap.ext (one_smul (AbsoluteGaloisGroup F))
        simp only [h1]; exact PiTensorProduct.map_one
      map_mul' g h := by
        have hm : act (g * h) = act g * act h := LinearMap.ext (mul_smul g h)
        simp only [hm]; exact PiTensorProduct.map_mul _ _ }
  { smul g x := hom g x
    one_smul x := by change hom 1 x = x; rw [map_one]; rfl
    mul_smul g h x := by change hom (g * h) x = _; rw [map_mul]; rfl
    smul_zero g := map_zero (hom g)
    smul_add g x y := map_add (hom g) x y }

/-- The diagonal $G_F$-action commutes with $\mathbb{Z}/m\mathbb{Z}$-scalar multiplication. -/
instance instSMulCommClassTateTwistZMod (m n : ℕ) :
    SMulCommClass (AbsoluteGaloisGroup F) (ZMod m) (TateTwist F m n) :=
  ⟨fun g r x ↦ map_smul (PiTensorProduct.map (fun _ : Fin n ↦
    ({ toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g } :
      TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toZModLinearMap (n := m))) r x⟩

/-- Componentwise Galois action on a pure tensor in $\mu_m^{\otimes n}$. -/
@[simp, grind =] theorem tateTwist_smul_tprod {m n : ℕ} (g : AbsoluteGaloisGroup F)
    (f : Fin n → TauCeti.KummerCoeff F m) :
    g • PiTensorProduct.tprod (ZMod m) f = PiTensorProduct.tprod (ZMod m) (fun i ↦ g • f i) :=
  PiTensorProduct.map_tprod _ f

/-- Every element of $\mu_m^{\otimes n}$ is killed by $m$. -/
@[simp, grind =] theorem nsmul_tateTwist_eq_zero (m n : ℕ) (x : TateTwist F m n) : m • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]

/-- The diagonal $G_F$-action on the discrete module $\mu_m^{\otimes n}$ is continuous. -/
instance instContinuousSMulTateTwist (m n : ℕ) :
    ContinuousSMul (AbsoluteGaloisGroup F) (TateTwist F m n) :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      let H : Subgroup (AbsoluteGaloisGroup F) :=
        ⨅ i : Fin n, MulAction.stabilizer (AbsoluteGaloisGroup F) (f i)
      have hH : IsOpen (H : Set (AbsoluteGaloisGroup F)) := by
        have hcoe : (H : Set (AbsoluteGaloisGroup F)) =
            ⋂ i : Fin n, (MulAction.stabilizer (AbsoluteGaloisGroup F) (f i) : Set _) := by
          ext g; simp [H]
        rw [hcoe]; exact isOpen_iInter_of_finite fun i ↦
          continuousSMul_iff_stabilizer_isOpen.mp inferInstance (f i)
      refine Subgroup.isOpen_mono (H₁ := H) (fun g hg ↦ ?_) hH
      simp only [H, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hg ⊢
      rw [smul_comm, tateTwist_smul_tprod]; congr 2; exact funext hg
    | add x y hx hy =>
      refine Subgroup.isOpen_mono (H₁ := MulAction.stabilizer (AbsoluteGaloisGroup F) x ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) y) (fun g hg ↦ ?_) (hx.inter hy)
      simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg ⊢
      rw [smul_add, hg.1, hg.2]

/-- The smooth discrete topological $G_F$-representation attached to $\mu_m^{\otimes n}$. -/
noncomputable abbrev tateTwistRep (m n : ℕ) : TopRep ℤ (AbsoluteGaloisGroup F) :=
  TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TateTwist F m n)

/-- The Galois action on $\mu_m^{\otimes 0}$ is trivial. -/
@[simp, grind =] theorem tateTwist_zero_smul (m : ℕ) (g : AbsoluteGaloisGroup F)
    (x : TateTwist F m 0) : g • x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f => rw [smul_comm, tateTwist_smul_tprod]; congr 2; exact Subsingleton.elim _ _
  | add x y hx hy =>
    exact ((instDistribMulActionTateTwist F m 0).smul_add g x y).trans (by rw [hx, hy])

/-- Canonical additive equivalence $\mu_m^{\otimes 0} \simeq_+ \mathbb{Z}/m\mathbb{Z}$. -/
noncomputable def tateTwistZeroAddEquiv (m : ℕ) : TateTwist F m 0 ≃+ ZMod m :=
  (PiTensorProduct.isEmptyEquiv (Fin 0)).toAddEquiv

/-- `tateTwistZeroAddEquiv F m` sends the empty pure tensor to $1 \in \mathbb{Z}/m\mathbb{Z}$. -/
@[simp, grind =] theorem tateTwistZeroAddEquiv_tprod (m : ℕ)
    (f : Fin 0 → TauCeti.KummerCoeff F m) :
    tateTwistZeroAddEquiv F m (PiTensorProduct.tprod (ZMod m) f) = 1 :=
  PiTensorProduct.isEmptyEquiv_apply_tprod _ f

/-- The inverse of `tateTwistZeroAddEquiv F m` scales the empty pure tensor by
$r \in \mathbb{Z}/m\mathbb{Z}$. -/
@[simp, grind =] theorem tateTwistZeroAddEquiv_symm_apply (m : ℕ) (r : ZMod m) :
    (tateTwistZeroAddEquiv F m).symm r = r • PiTensorProduct.tprod (ZMod m) Fin.elim0 := by
  change (PiTensorProduct.isEmptyEquiv (Fin 0)).symm r = _
  rw [PiTensorProduct.isEmptyEquiv_symm_apply]; congr 2

/-- Canonical additive equivalence $\mu_m^{\otimes 1} \simeq_+ \mu_m(F^{\mathrm{s}})$. -/
noncomputable def tateTwistOneAddEquiv (m : ℕ) : TateTwist F m 1 ≃+ TauCeti.KummerCoeff F m :=
  (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toAddEquiv

/-- Evaluation of `tateTwistOneAddEquiv F m` on a length-$1$ pure tensor. -/
@[simp, grind =] theorem tateTwistOneAddEquiv_tprod (m : ℕ)
    (f : Fin 1 → TauCeti.KummerCoeff F m) :
    tateTwistOneAddEquiv F m (PiTensorProduct.tprod (ZMod m) f) = f 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod _ f

/-- Evaluation of the inverse of `tateTwistOneAddEquiv F m` as a length-$1$ pure tensor. -/
@[simp, grind =] theorem tateTwistOneAddEquiv_symm_apply (m : ℕ) (x : TauCeti.KummerCoeff F m) :
    (tateTwistOneAddEquiv F m).symm x = PiTensorProduct.tprod (ZMod m) (fun _ ↦ x) :=
  PiTensorProduct.subsingletonEquiv_symm_apply' (0 : Fin 1) x

/-- `tateTwistOneAddEquiv F m` is $G_F$-equivariant. -/
theorem tateTwistOneAddEquiv_smul (m : ℕ) (g : AbsoluteGaloisGroup F) (x : TateTwist F m 1) :
    tateTwistOneAddEquiv F m (g • x) = g • tateTwistOneAddEquiv F m x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    let e := PiTensorProduct.subsingletonEquiv (R := ZMod m)
      (s := fun _ : Fin 1 ↦ TauCeti.KummerCoeff F m) (0 : Fin 1)
    change e (g • (r • PiTensorProduct.tprod (ZMod m) f)) =
      g • e (r • PiTensorProduct.tprod (ZMod m) f)
    rw [smul_comm g r, e.map_smul, e.map_smul, tateTwist_smul_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]
    exact (({ toFun := (g • ·), map_zero' := smul_zero g, map_add' := smul_add g } :
      TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m).toZModLinearMap
        (n := m).map_smul r (f 0)).symm
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Canonical isomorphism `tateTwistRep F m 1 ≅ ofDiscreteModule ℤ G_F (KummerCoeff F m)`. -/
noncomputable def tateTwistOneIso (m : ℕ) :
    tateTwistRep F m 1 ≅
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
  TauCeti.ofDiscreteModuleIso (tateTwistOneAddEquiv F m).toIntLinearEquiv
    (tateTwistOneAddEquiv_smul F m)

/-- Underlying map of `(tateTwistOneIso F m).hom` agrees with `tateTwistOneAddEquiv F m`. -/
@[simp, grind =] theorem tateTwistOneIso_hom_hom_apply (m : ℕ) (x : TateTwist F m 1) :
    (tateTwistOneIso F m).hom.hom x = tateTwistOneAddEquiv F m x := by
  have h := TauCeti.ofDiscreteModuleIso_hom (tateTwistOneAddEquiv F m).toIntLinearEquiv
    (tateTwistOneAddEquiv_smul F m)
  exact (congrArg (fun f ↦ f.hom x) h).trans (TauCeti.ofDiscreteModuleMap_hom_apply _ _ x)

/-- Underlying map of `(tateTwistOneIso F m).inv` agrees with `(tateTwistOneAddEquiv F m).symm`. -/
@[simp, grind =] theorem tateTwistOneIso_inv_hom_apply (m : ℕ) (x : TauCeti.KummerCoeff F m) :
    (tateTwistOneIso F m).inv.hom x = (tateTwistOneAddEquiv F m).symm x :=
  TauCeti.ofDiscreteModuleIso_inv_hom_apply _ _ x

private noncomputable def tateTwistMulLin (m a b : ℕ) :
    TateTwist F m a →ₗ[ZMod m] TateTwist F m b →ₗ[ZMod m] TateTwist F m (a + b) :=
  (TensorProduct.mk (ZMod m) _ _).compr₂
    (TensorPower.mulEquiv : _ ≃ₗ[ZMod m] TateTwist F m (a + b)).toLinearMap

private noncomputable def tateTwistMulBiadd (m a b : ℕ) :
    TateTwist F m a →+ TateTwist F m b →+ TateTwist F m (a + b) where
  toFun x := (tateTwistMulLin F m a b x).toAddMonoidHom
  map_zero' := by ext y; simp [tateTwistMulLin]
  map_add' x₁ x₂ := by ext y; simp [tateTwistMulLin]

private theorem tateTwistMulBiadd_smul (m a b : ℕ) (g : AbsoluteGaloisGroup F)
    (x : TateTwist F m a) (y : TateTwist F m b) :
    tateTwistMulBiadd F m a b (g • x) (g • y) = g • tateTwistMulBiadd F m a b x y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s h =>
      have hmul (c d : ZMod m) (u : TateTwist F m a) (v : TateTwist F m b) :
          tateTwistMulBiadd F m a b (c • u) (d • v) = (c * d) • tateTwistMulBiadd F m a b u v := by
        change tateTwistMulLin F m a b (c • u) (d • v) = (c * d) • tateTwistMulLin F m a b u v
        rw [LinearMap.map_smul₂, map_smul, smul_smul]
      have htprod (p : Fin a → TauCeti.KummerCoeff F m) (q : Fin b → TauCeti.KummerCoeff F m) :
          tateTwistMulBiadd F m a b (PiTensorProduct.tprod (ZMod m) p)
            (PiTensorProduct.tprod (ZMod m) q) = PiTensorProduct.tprod (ZMod m) (Fin.append p q) :=
        TensorPower.tprod_mul_tprod (ZMod m) p q
      rw [smul_comm g r, smul_comm g s, hmul, hmul, smul_comm g (r * s), tateTwist_smul_tprod,
        tateTwist_smul_tprod, htprod, htprod, tateTwist_smul_tprod]
      congr 2; funext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
    | add y₁ y₂ hy₁ hy₂ => rw [smul_add, map_add, map_add, smul_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [smul_add, map_add, AddMonoidHom.add_apply, map_add, AddMonoidHom.add_apply, smul_add,
      hx₁, hx₂]

/-- The $G_F$-equivariant multiplication pairing $\mu_m^{\otimes a} \times \mu_m^{\otimes b} \to
\mu_m^{\otimes (a+b)}$ as a `TauCeti.TopPairing`. -/
noncomputable def tateTwistMulPairing (m a b : ℕ) :
    TauCeti.TopPairing (tateTwistRep F m a) (tateTwistRep F m b) (tateTwistRep F m (a + b)) :=
  TauCeti.ofDiscreteModulePairing (tateTwistMulBiadd F m a b) (tateTwistMulBiadd_smul F m a b)

/-- Pointwise evaluation of the bilinear map underlying `tateTwistMulPairing F m a b` agrees with
graded multiplication on `TensorPower`. -/
@[simp, grind =] theorem tateTwistMulPairing_bil_apply (m a b : ℕ)
    (x : TateTwist F m a) (y : TateTwist F m b) :
    (tateTwistMulPairing F m a b).bil x y = GradedMonoid.GMul.mul x y :=
  TauCeti.ofDiscreteModulePairing_bil_apply _ _ x y

end TateTwist

/-! ### Graded Galois Cohomology Ring and the Galois Symbol -/

section GaloisSymbol

variable (F : Type u) [Field F]

/-- The **graded Galois cohomology ring** $\bigoplus_{n \in \mathbb{N}}
H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$ of a field $F$ with mod-$m$ Tate-twisted
coefficients. -/
abbrev GaloisCohomologyRing (m : ℕ) : Type u :=
  ⨁ n : ℕ, continuousCohomology n (tateTwistRep F m n)

private theorem eqToHom_tateTwistRep_apply (m : ℕ) {i j : ℕ} (h : i = j) (x : TateTwist F m i) :
    (eqToHom (congrArg (tateTwistRep F m) h)).hom x =
      TensorPower.cast (ZMod m) (TauCeti.KummerCoeff F m) h x := by
  subst h; simp; rfl

private theorem coeffMap_eqToHom_heq (m : ℕ) {i j k : ℕ} (h : i = j)
    (x : continuousCohomology k (tateTwistRep F m i)) :
    TauCeti.ContinuousCohomology.coeffMap (eqToHom (congrArg (tateTwistRep F m) h)) k x ≍ x := by
  subst h; simp

private noncomputable def postcompPairing {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G]
    {X Y Z Z' : TopRep.{u} R G} (P : TauCeti.TopPairing X Y Z) (e : Z ⟶ Z') :
    TauCeti.TopPairing X Y Z' where
  bil := P.bil.compr₂ e.hom.toContinuousLinearMap.toLinearMap
  cont := e.hom.continuous.comp P.cont
  equivariant g x y := by
    simp only [LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, P.equivariant]
    exact e.hom.isIntertwining g (P.bil x y)

private theorem coeffMap_cup_eq_postcomp {R : Type*} [CommRing R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y Z Z' : TopRep.{u} R G} (P : TauCeti.TopPairing X Y Z) (e : Z ⟶ Z')
    (a b : ℕ) (x : continuousCohomology a X) (y : continuousCohomology b Y) :
    TauCeti.ContinuousCohomology.coeffMap e (a + b) (P.cup a b x y) =
      (postcompPairing P e).cup a b x y := by
  have h := P.cup_coeffMap (postcompPairing P e) (𝟙 X) (𝟙 Y) e
    (fun x y ↦ by simp [postcompPairing, ContIntertwiningMap.id_apply]; rfl) a b x y
  simpa using h

/-- The graded ring structure on $n \mapsto H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$ induced
by the cup product along `tateTwistMulPairing`. -/
noncomputable instance instGRingContinuousCohomologyTateTwist (m : ℕ) :
    DirectSum.GRing (fun n ↦ continuousCohomology n (tateTwistRep F m n)) :=
  let gmul : GradedMonoid.GMul (fun n ↦ continuousCohomology n (tateTwistRep F m n)) :=
    ⟨fun {a b} x y ↦ (tateTwistMulPairing F m a b).cup a b x y⟩
  let u₀ : TateTwist F m 0 := PiTensorProduct.tprod (ZMod m) Fin.elim0
  let hu₀ : ∀ g : AbsoluteGaloisGroup F, (tateTwistRep F m 0).ρ g u₀ = u₀ :=
    fun g ↦ tateTwist_zero_smul F m g u₀
  let gone : GradedMonoid.GOne (fun n ↦ continuousCohomology n (tateTwistRep F m n)) :=
    ⟨TauCeti.ContinuousCohomology.degreeZeroClass (tateTwistRep F m 0) u₀ hu₀⟩
  { __ := gmul
    __ := gone
    one_mul := fun ⟨n, x⟩ ↦ Sigma.ext (Nat.zero_add n) <| by
      let e : tateTwistRep F m (0 + n) ⟶ tateTwistRep F m n :=
        eqToHom (congrArg (tateTwistRep F m) (Nat.zero_add n))
      have hleft : ∀ v : TateTwist F m n,
          (postcompPairing (tateTwistMulPairing F m 0 n) e).bil u₀ v = v := fun v ↦ by
        change e.hom ((tateTwistMulPairing F m 0 n).bil u₀ v) = v
        rw [tateTwistMulPairing_bil_apply, eqToHom_tateTwistRep_apply]; exact TensorPower.one_mul v
      have h2 : TauCeti.ContinuousCohomology.coeffMap e (0 + n)
          ((tateTwistMulPairing F m 0 n).cup 0 n gone.one x) =
          (TauCeti.ContinuousCohomology.degreeCast (tateTwistRep F m n) (Nat.zero_add n).symm).hom
            x := by
        rw [coeffMap_cup_eq_postcomp]
        exact (postcompPairing (tateTwistMulPairing F m 0 n) e).cup_one_left u₀ hleft hu₀ n x
      exact (coeffMap_eqToHom_heq F m (Nat.zero_add n) _).symm.trans ((heq_of_eq h2).trans
        (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq (Nat.zero_add n).symm x))
    mul_one := fun ⟨n, x⟩ ↦ Sigma.ext (Nat.add_zero n) <| by
      have hright : ∀ v : TateTwist F m n, (tateTwistMulPairing F m n 0).bil v u₀ = v := fun v ↦ by
        rw [tateTwistMulPairing_bil_apply]
        have hm1 := TensorPower.mul_one v
        rw [TensorPower.cast_refl, LinearEquiv.refl_apply] at hm1; exact hm1
      exact heq_of_eq ((tateTwistMulPairing F m n 0).cup_one_right u₀ hright hu₀ n x)
    mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ Sigma.ext (Nat.add_assoc a b c) <| by
      let h : a + b + c = a + (b + c) := Nat.add_assoc a b c
      let e : tateTwistRep F m (a + b + c) ⟶ tateTwistRep F m (a + (b + c)) :=
        eqToHom (congrArg (tateTwistRep F m) h)
      have hcoeff : ∀ (u : TateTwist F m a) (v : TateTwist F m b) (w : TateTwist F m c),
          (postcompPairing (tateTwistMulPairing F m (a + b) c) e).bil
              ((tateTwistMulPairing F m a b).bil u v) w =
            (tateTwistMulPairing F m a (b + c)).bil u
              ((tateTwistMulPairing F m b c).bil v w) := fun u v w ↦ by
        change e.hom ((tateTwistMulPairing F m (a + b) c).bil
          ((tateTwistMulPairing F m a b).bil u v) w) = _
        simp only [tateTwistMulPairing_bil_apply]; rw [eqToHom_tateTwistRep_apply]
        exact TensorPower.mul_assoc u v w
      have h2 : TauCeti.ContinuousCohomology.coeffMap e (a + b + c)
          ((tateTwistMulPairing F m (a + b) c).cup (a + b) c
            ((tateTwistMulPairing F m a b).cup a b x y) z) =
          (TauCeti.ContinuousCohomology.degreeCast (tateTwistRep F m (a + (b + c))) h.symm).hom
            ((tateTwistMulPairing F m a (b + c)).cup a (b + c) x
              ((tateTwistMulPairing F m b c).cup b c y z)) := by
        rw [coeffMap_cup_eq_postcomp]
        exact (tateTwistMulPairing F m a b).cup_assoc
          (postcompPairing (tateTwistMulPairing F m (a + b) c) e)
          (tateTwistMulPairing F m b c) (tateTwistMulPairing F m a (b + c)) hcoeff a b c x y z
      exact (coeffMap_eqToHom_heq F m h _).symm.trans ((heq_of_eq h2).trans
        (TauCeti.ContinuousCohomology.degreeCast_hom_apply_heq h.symm _))
    mul_zero := fun {i j} x ↦ ((tateTwistMulPairing F m i j).cup i j x).map_zero
    zero_mul := fun {i j} y ↦
      (AddMonoidHom.mk' (fun a ↦ (tateTwistMulPairing F m i j).cup i j a y) (fun a b ↦
        congrArg (fun f ↦ f y) (((tateTwistMulPairing F m i j).cup i j).map_add' a b))).map_zero
    mul_add := fun {i j} x y z ↦ ((tateTwistMulPairing F m i j).cup i j x).map_add y z
    add_mul := fun {i j} x y z ↦
      congrArg (fun f ↦ f z) (((tateTwistMulPairing F m i j).cup i j).map_add' x y)
    natCast := fun k ↦ k • gone.one
    natCast_zero := zero_nsmul _
    natCast_succ := fun k ↦ succ_nsmul _ k
    intCast := fun k ↦ k • gone.one
    intCast_ofNat := fun k ↦ natCast_zsmul _ k
    intCast_negSucc_ofNat := fun k ↦ negSucc_zsmul _ k }

/-- The degree-$1$ Kummer homomorphism $\mathrm{Additive}(F^\times) \to_+
H_{\mathrm{cont}}^1(G_F, \mu_m^{\otimes 1})$. -/
noncomputable def galoisSymbolDegOne (m : ℕ) (hm : IsUnit (m : F)) :
    Additive Fˣ →+ continuousCohomology 1 (tateTwistRep F m 1) :=
  (TauCeti.ContinuousCohomology.coeffMap (tateTwistOneIso F m).inv
    1).hom.toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.toMultiplicativeRight.symm (TauCeti.kummerMapCanonical F m hm))

/-- Evaluation of `galoisSymbolDegOne F m hm` on `Additive.ofMul u` recovers the canonical Kummer
class transported along `(tateTwistOneIso F m).inv`. -/
@[simp, grind =] theorem galoisSymbolDegOne_ofMul (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    galoisSymbolDegOne F m hm (Additive.ofMul u) =
      TauCeti.ContinuousCohomology.coeffMap (tateTwistOneIso F m).inv 1
        (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm u)) := by rfl

private noncomputable def tensorToGaloisCohomology (m : ℕ) (hm : IsUnit (m : F)) :
    TensorAlgebra ℤ (Additive Fˣ) →ₐ[ℤ] GaloisCohomologyRing F m :=
  TensorAlgebra.lift ℤ
    (((DirectSum.of (fun n ↦ continuousCohomology n (tateTwistRep F m n)) 1).comp
      (galoisSymbolDegOne F m hm)).toIntLinearMap)

private theorem galoisSymbolDegOne_cup_eq_zero_of_add_eq_one (m : ℕ) (hm : IsUnit (m : F))
    {u v : Fˣ} (huv : (u : F) + (v : F) = 1) :
    (tateTwistMulPairing F m 1 1).cup 1 1
        (galoisSymbolDegOne F m hm (Additive.ofMul u))
        (galoisSymbolDegOne F m hm (Additive.ofMul v)) = 0 := by
  have : R1Space (AbsoluteGaloisGroup F) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup F) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have : LocallyCompactSpace (AbsoluteGaloisGroup F) :=
    WeaklyLocallyCompactSpace.locallyCompactSpace
  let μ : TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ TateTwist F m 2 :=
    { toFun x := (tateTwistMulBiadd F m 1 1 ((tateTwistOneAddEquiv F m).symm x)).comp
        (tateTwistOneAddEquiv F m).symm.toAddMonoidHom
      map_zero' := AddMonoidHom.ext fun y ↦ by
        change tateTwistMulBiadd F m 1 1 ((tateTwistOneAddEquiv F m).symm 0) _ = 0
        rw [map_zero, map_zero, AddMonoidHom.zero_apply]
      map_add' x₁ x₂ := AddMonoidHom.ext fun y ↦ by
        change tateTwistMulBiadd F m 1 1 ((tateTwistOneAddEquiv F m).symm (x₁ + x₂)) _ = _
        rw [map_add, map_add, AddMonoidHom.add_apply]; rfl }
  have hsymm_smul : ∀ (g : AbsoluteGaloisGroup F) (x : TauCeti.KummerCoeff F m),
      (tateTwistOneAddEquiv F m).symm (g • x) = g • (tateTwistOneAddEquiv F m).symm x :=
    fun g x ↦ (tateTwistOneAddEquiv F m).injective (by
      rw [AddEquiv.apply_symm_apply, tateTwistOneAddEquiv_smul, AddEquiv.apply_symm_apply])
  have hμ : ∀ (g : AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m),
      μ (g • x) (g • y) = g • μ x y := fun g x y ↦ by
    change tateTwistMulBiadd F m 1 1 ((tateTwistOneAddEquiv F m).symm (g • x))
        ((tateTwistOneAddEquiv F m).symm (g • y)) =
      g • tateTwistMulBiadd F m 1 1 ((tateTwistOneAddEquiv F m).symm x)
        ((tateTwistOneAddEquiv F m).symm y)
    rw [hsymm_smul, hsymm_smul, tateTwistMulBiadd_smul]
  have hcompat : ∀ (x y : TauCeti.KummerCoeff F m),
      (𝟙 (tateTwistRep F m 2)) ((TauCeti.ofDiscreteModulePairing μ hμ).bil x y) =
        (tateTwistMulPairing F m 1 1).bil
          ((tateTwistOneIso F m).inv x) ((tateTwistOneIso F m).inv y) := fun x y ↦ by
    change (TopRep.Hom.hom (𝟙 (tateTwistRep F m 2)))
        ((TauCeti.ofDiscreteModulePairing μ hμ).bil x y) =
      (tateTwistMulPairing F m 1 1).bil
        ((tateTwistOneIso F m).inv.hom x) ((tateTwistOneIso F m).inv.hom y)
    rw [TauCeti.ofDiscreteModulePairing_bil_apply, tateTwistOneIso_inv_hom_apply,
      tateTwistOneIso_inv_hom_apply, tateTwistMulPairing_bil_apply]; rfl
  have hcup := (TauCeti.ofDiscreteModulePairing μ hμ).cup_coeffMap (tateTwistMulPairing F m 1 1)
    (tateTwistOneIso F m).inv (tateTwistOneIso F m).inv (𝟙 (tateTwistRep F m 2)) hcompat 1 1
    (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm u))
    (Multiplicative.toAdd (TauCeti.kummerMapCanonical F m hm v))
  rw [TauCeti.ContinuousCohomology.coeffMap_id, CategoryTheory.id_apply] at hcup
  rw [galoisSymbolDegOne_ofMul, galoisSymbolDegOne_ofMul, ← hcup,
    TauCeti.explicitIso_kummerMap, TauCeti.explicitIso_kummerMap,
    TauCeti.ContCohomology.explicitAddEquiv_cup11,
    TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one μ hμ hm huv, map_zero]

private theorem tensorToGaloisCohomology_eq_zero_of_mem_steinbergIdeal (m : ℕ)
    (hm : IsUnit (m : F)) (a : TensorAlgebra ℤ (Additive Fˣ)) (ha : a ∈ steinbergIdeal F) :
    tensorToGaloisCohomology F m hm a = 0 := by
  rw [steinbergIdeal_def, steinbergTwoSidedIdeal_def, TwoSidedIdeal.mem_asIdeal] at ha
  induction ha using TwoSidedIdeal.span_induction with
  | mem z hz =>
    rw [mem_steinbergRelators_iff] at hz; obtain ⟨u, v, huv, rfl⟩ := hz
    rw [map_mul]
    simp only [tensorToGaloisCohomology, TensorAlgebra.lift_ι_apply,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, DirectSum.of_mul_of]
    change DirectSum.of (fun n ↦ continuousCohomology n (tateTwistRep F m n)) (1 + 1)
      ((tateTwistMulPairing F m 1 1).cup 1 1
        (galoisSymbolDegOne F m hm (Additive.ofMul u))
        (galoisSymbolDegOne F m hm (Additive.ofMul v))) = 0
    rw [galoisSymbolDegOne_cup_eq_zero_of_add_eq_one F m hm huv, map_zero]
  | zero => exact map_zero _
  | add _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | neg _ _ ih => rw [map_neg, ih, neg_zero]
  | left_absorb _ _ _ ih => rw [map_mul, ih, mul_zero]
  | right_absorb _ _ _ ih => rw [map_mul, ih, zero_mul]

/-- The **graded Galois symbol algebra homomorphism**
$K_*^{\mathrm{M}}(F) \to_{\mathbb{Z}} \bigoplus_n H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$. -/
noncomputable def galoisSymbolAlgebra (m : ℕ) (hm : IsUnit (m : F)) :
    MilnorKAlgebra F →ₐ[ℤ] GaloisCohomologyRing F m :=
  Ideal.Quotient.liftₐ (steinbergIdeal F) (tensorToGaloisCohomology F m hm)
    (tensorToGaloisCohomology_eq_zero_of_mem_steinbergIdeal F m hm)

/-- Evaluation of `galoisSymbolAlgebra F m hm` on a unit symbol `ofUnit u` lands in degree $1$. -/
@[simp, grind =] theorem galoisSymbolAlgebra_ofUnit (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    galoisSymbolAlgebra F m hm (ofUnit u) =
      DirectSum.of (fun n ↦ continuousCohomology n (tateTwistRep F m n)) 1
        (galoisSymbolDegOne F m hm (Additive.ofMul u)) := by
  rw [ofUnit_def, MilnorKAlgebra.mk_def]; exact TensorAlgebra.lift_ι_apply _ _

/-- The unreduced degree-$n$ Galois symbol $K_n^{\mathrm{M}}(F) \to_+
H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$. -/
noncomputable def galoisSymbolUnmod (m : ℕ) (hm : IsUnit (m : F)) (n : ℕ) :
    MilnorKGroup F n →+ continuousCohomology n (tateTwistRep F m n) :=
  ((DirectSum.component ℤ ℕ (fun k ↦ continuousCohomology k (tateTwistRep F m k))
    n).toAddMonoidHom.comp (galoisSymbolAlgebra F m hm).toAddMonoidHom).comp
      (MilnorKAlgebra.homogeneous F n).subtype.toAddMonoidHom

/-- Unfolding lemma for `PaperLib.MilnorKTheory.galoisSymbolUnmod`. -/
theorem galoisSymbolUnmod_def (m : ℕ) (hm : IsUnit (m : F)) (n : ℕ) (x : MilnorKGroup F n) :
    galoisSymbolUnmod F m hm n x = (galoisSymbolAlgebra F m hm x.1) n := by rfl

/-- Evaluation of the degree-$0$ unreduced Galois symbol on $1 \in K_0^{\mathrm{M}}(F)$. -/
@[simp, grind =] theorem galoisSymbolUnmod_one_zero (m : ℕ) (hm : IsUnit (m : F)) :
    galoisSymbolUnmod F m hm 0 ⟨1, SetLike.GradedOne.one_mem⟩ =
      TauCeti.ContinuousCohomology.degreeZeroClass (tateTwistRep F m 0)
        (PiTensorProduct.tprod (ZMod m) Fin.elim0) (fun g ↦ tateTwist_zero_smul F m g _) := by
  rw [galoisSymbolUnmod_def, map_one]; exact DirectSum.of_eq_same 0 _

/-- Evaluation of the degree-$1$ unreduced Galois symbol on a symbol $\{u\}$. -/
@[simp, grind =] theorem galoisSymbolUnmod_symbol₁ (m : ℕ) (hm : IsUnit (m : F)) (u : Fˣ) :
    galoisSymbolUnmod F m hm 1 (symbol₁ u) = galoisSymbolDegOne F m hm (Additive.ofMul u) := by
  rw [galoisSymbolUnmod_def, coe_symbol₁, galoisSymbolAlgebra_ofUnit]
  exact DirectSum.of_eq_same 1 _

/-- Evaluation of the degree-$2$ unreduced Galois symbol on a symbol $\{u, v\}$ as a cup
product. -/
@[simp, grind =] theorem galoisSymbolUnmod_symbol₂ (m : ℕ) (hm : IsUnit (m : F)) (u v : Fˣ) :
    galoisSymbolUnmod F m hm 2 (symbol₂ u v) =
      (tateTwistMulPairing F m 1 1).cup 1 1
        (galoisSymbolDegOne F m hm (Additive.ofMul u))
        (galoisSymbolDegOne F m hm (Additive.ofMul v)) := by
  rw [galoisSymbolUnmod_def, coe_symbol₂, map_mul, galoisSymbolAlgebra_ofUnit,
    galoisSymbolAlgebra_ofUnit, DirectSum.of_mul_of]
  exact DirectSum.of_eq_same 2 _

/-- Evaluation of the degree-$n$ unreduced Galois symbol on a general Milnor symbol. -/
@[simp, grind =] theorem galoisSymbolUnmod_symbol (m : ℕ) (hm : IsUnit (m : F)) {n : ℕ}
    (u : Fin n → Fˣ) :
    galoisSymbolUnmod F m hm n (symbol u) =
      ((List.ofFn fun i ↦
          DirectSum.of (fun k ↦ continuousCohomology k (tateTwistRep F m k)) 1
            (galoisSymbolDegOne F m hm (Additive.ofMul (u i)))).prod) n := by
  rw [galoisSymbolUnmod_def, coe_symbol, map_list_prod, List.map_ofFn]
  congr 3; funext i; exact galoisSymbolAlgebra_ofUnit F m hm (u i)

/-- Every class in $H_{\mathrm{cont}}^k(G_F, \mu_m^{\otimes n})$ is killed by $m$. -/
@[simp, grind =] theorem nsmul_continuousCohomology_tateTwist_eq_zero (m n k : ℕ)
    (c : continuousCohomology k (tateTwistRep F m n)) : m • c = 0 :=
  TauCeti.ContinuousCohomology.nsmul_continuousCohomology_eq_zero
    (nsmul_tateTwist_eq_zero F m n) k c

private theorem nsmulSubgroup_le_ker_galoisSymbolUnmod (m : ℕ) (hm : IsUnit (m : F)) (n : ℕ) :
    nsmulSubgroup F n m ≤ (galoisSymbolUnmod F m hm n).ker := by
  rintro _ ⟨y, rfl⟩
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, map_nsmul,
    nsmul_continuousCohomology_tateTwist_eq_zero]

/-- The **Galois symbol** (norm residue homomorphism)
$h_{F, m, n} : K_n^{\mathrm{M}}(F) / m K_n^{\mathrm{M}}(F) \to_+
H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$. -/
noncomputable def galoisSymbol (m : ℕ) (hm : IsUnit (m : F)) (n : ℕ) :
    MilnorKGroupMod F n m →+ continuousCohomology n (tateTwistRep F m n) :=
  QuotientAddGroup.lift (nsmulSubgroup F n m) (galoisSymbolUnmod F m hm n)
    (nsmulSubgroup_le_ker_galoisSymbolUnmod F m hm n)

/-- Evaluation of `galoisSymbol F m hm n` on the mod-$m$ class of $x \in K_n^{\mathrm{M}}(F)$
agrees with `galoisSymbolUnmod F m hm n x`. -/
@[simp, grind =] theorem galoisSymbol_mk (m : ℕ) (hm : IsUnit (m : F)) (n : ℕ)
    (x : MilnorKGroup F n) :
    galoisSymbol F m hm n (toMilnorKGroupMod F n m x) = galoisSymbolUnmod F m hm n x := by rfl

end GaloisSymbol

/-! ### Norm Residue Isomorphism Theorem (Bloch–Kato Conjecture) and Corollaries -/

section NormResidue

variable {F : Type u} [Field F]

/-- **Norm residue isomorphism theorem (Bloch–Kato conjecture; Voevodsky 2011, Rost)**: for every
field $F$, $m$ invertible in $F$, and $n \in \mathbb{N}$, the Galois symbol
$h_{F, m, n} : K_n^{\mathrm{M}}(F) / m K_n^{\mathrm{M}}(F) \to
H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$ is bijective. -/
megatheorem norm_residue_bijective {m : ℕ} (hm : IsUnit (m : F)) (n : ℕ) :
    Function.Bijective (galoisSymbol F m hm n)

/-- The norm residue isomorphism $K_n^{\mathrm{M}}(F) / m \simeq_+
H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$. -/
@[megatheorem_corollary] noncomputable def normResidueAddEquiv {m : ℕ} (hm : IsUnit (m : F))
    (n : ℕ) : MilnorKGroupMod F n m ≃+ continuousCohomology n (tateTwistRep F m n) :=
  AddEquiv.ofBijective (galoisSymbol F m hm n) (norm_residue_bijective hm n)

/-- Pointwise evaluation of `normResidueAddEquiv`. -/
@[megatheorem_corollary] theorem normResidueAddEquiv_apply {m : ℕ}
    (hm : IsUnit (m : F)) (n : ℕ) (x : MilnorKGroupMod F n m) :
    normResidueAddEquiv hm n x = galoisSymbol F m hm n x := by rfl

/-- Injectivity of the Galois symbol $h_{F, m, n}$. -/
@[megatheorem_corollary] theorem galoisSymbol_injective {m : ℕ} (hm : IsUnit (m : F)) (n : ℕ) :
    Function.Injective (galoisSymbol F m hm n) := (norm_residue_bijective hm n).1

/-- Surjectivity of the Galois symbol $h_{F, m, n}$. -/
@[megatheorem_corollary] theorem galoisSymbol_surjective {m : ℕ} (hm : IsUnit (m : F)) (n : ℕ) :
    Function.Surjective (galoisSymbol F m hm n) := (norm_residue_bijective hm n).2

/-- Surjectivity of the unreduced Galois symbol $K_n^{\mathrm{M}}(F) \to
H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$. -/
@[megatheorem_corollary] theorem galoisSymbolUnmod_surjective {m : ℕ} (hm : IsUnit (m : F))
    (n : ℕ) : Function.Surjective (galoisSymbolUnmod F m hm n) := fun y ↦ by
  obtain ⟨q, rfl⟩ := galoisSymbol_surjective hm n y
  obtain ⟨x, rfl⟩ := toMilnorKGroupMod_surjective F n m q
  exact ⟨x, (galoisSymbol_mk F m hm n x).symm⟩

/-- The kernel of `galoisSymbolUnmod F m hm n` is $m \cdot K_n^{\mathrm{M}}(F)$. -/
@[megatheorem_corollary] theorem ker_galoisSymbolUnmod {m : ℕ} (hm : IsUnit (m : F)) (n : ℕ) :
    (galoisSymbolUnmod F m hm n).ker = nsmulSubgroup F n m := by
  ext x
  rw [AddMonoidHom.mem_ker, ← galoisSymbol_mk F m hm n x, ← (galoisSymbol F m hm n).map_zero,
    (galoisSymbol_injective hm n).eq_iff, toMilnorKGroupMod_eq_zero_iff, mem_nsmulSubgroup_iff]

/-- Pointwise form of `ker_galoisSymbolUnmod`. -/
@[megatheorem_corollary] theorem galoisSymbolUnmod_eq_zero_iff {m : ℕ} (hm : IsUnit (m : F))
    (n : ℕ) (x : MilnorKGroup F n) :
    galoisSymbolUnmod F m hm n x = 0 ↔ ∃ y : MilnorKGroup F n, m • y = x := by
  rw [← AddMonoidHom.mem_ker, ker_galoisSymbolUnmod hm n, mem_nsmulSubgroup_iff]

/-- **Merkurjev–Suslin theorem (1982)**: degree-$2$ bijectivity of $h_{F, m, 2}$. -/
@[megatheorem_corollary] theorem merkurjev_suslin_bijective {m : ℕ} (hm : IsUnit (m : F)) :
    Function.Bijective (galoisSymbol F m hm 2) := norm_residue_bijective hm 2

/-- Additive equivalence form of the **Merkurjev–Suslin theorem (1982)**. -/
@[megatheorem_corollary] noncomputable def merkurjevSuslinAddEquiv {m : ℕ}
    (hm : IsUnit (m : F)) :
    MilnorKGroupMod F 2 m ≃+ continuousCohomology 2 (tateTwistRep F m 2) :=
  normResidueAddEquiv hm 2

/-- Pointwise evaluation of `merkurjevSuslinAddEquiv`. -/
@[megatheorem_corollary] theorem merkurjevSuslinAddEquiv_apply {m : ℕ} (hm : IsUnit (m : F))
    (x : MilnorKGroupMod F 2 m) :
    merkurjevSuslinAddEquiv hm x = galoisSymbol F m hm 2 x :=
  normResidueAddEquiv_apply hm 2 x

/-- **Milnor conjecture (Voevodsky 2003)**: mod-$2$ bijectivity of $h_{F, 2, n}$. -/
@[megatheorem_corollary] theorem milnor_conjecture_bijective (h2 : IsUnit (2 : F)) (n : ℕ) :
    Function.Bijective (galoisSymbol F 2 h2 n) := norm_residue_bijective h2 n

/-- Additive equivalence form of the **Milnor conjecture (Voevodsky 2003)**. -/
@[megatheorem_corollary] noncomputable def milnorConjectureAddEquiv (h2 : IsUnit (2 : F))
    (n : ℕ) : MilnorKGroupMod F n 2 ≃+ continuousCohomology n (tateTwistRep F 2 n) :=
  normResidueAddEquiv h2 n

/-- Pointwise evaluation of `milnorConjectureAddEquiv`. -/
@[megatheorem_corollary] theorem milnorConjectureAddEquiv_apply (h2 : IsUnit (2 : F)) (n : ℕ)
    (x : MilnorKGroupMod F n 2) :
    milnorConjectureAddEquiv h2 n x = galoisSymbol F 2 h2 n x :=
  normResidueAddEquiv_apply h2 n x

/-- **Finite-field vanishing**: for finite $F$, `IsUnit (m : F)`, and $n \ge 2$,
$H_{\mathrm{cont}}^n(G_F, \mu_m^{\otimes n})$ is trivial (`Subsingleton`). -/
@[megatheorem_corollary] theorem subsingleton_continuousCohomology_tateTwist_of_finite [Finite F]
    {m : ℕ} (hm : IsUnit (m : F)) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (continuousCohomology n (tateTwistRep F m n)) := by
  have : Fact (2 ≤ n) := ⟨hn⟩
  have : Subsingleton (MilnorKGroupMod F n m) := (toMilnorKGroupMod_surjective F n m).subsingleton
  exact (normResidueAddEquiv hm n).symm.toEquiv.subsingleton

end NormResidue

/-! ### Base-Case (under standard Lean axioms) Witnesses ($n = 0$ and $n = 1$) -/

section BaseCases

/-- **Degree-$0$ base case (under standard Lean axioms)**: $h_{F, m, 0}$ is bijective. -/
theorem galoisSymbol_zero_bijective {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    Function.Bijective (galoisSymbol F m hm 0) := by
  let invEquiv : (tateTwistRep F m 0).ρ.invariants ≃+ TateTwist F m 0 :=
    AddEquiv.ofBijective (tateTwistRep F m 0).ρ.invariants.subtype.toAddMonoidHom
      ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, (ContRepresentation.mem_invariants x).mpr
        (fun g ↦ tateTwist_zero_smul F m g x)⟩, rfl⟩⟩
  let zeroEquiv : continuousCohomology 0 (tateTwistRep F m 0) ≃+ ZMod m :=
    (_root_.ContinuousCohomology.zeroIso (tateTwistRep F m 0)).toContinuousLinearEquiv.toAddEquiv
      |>.trans (invEquiv.trans (tateTwistZeroAddEquiv F m))
  have hcomp : zeroEquiv.toAddMonoidHom.comp (galoisSymbol F m hm 0) =
      (milnorKGroupModZeroAddEquiv F m).toAddMonoidHom := by
    ext y; obtain ⟨k, rfl⟩ := (degreeZeroAddEquiv F).symm.surjective y
    have hyk : (degreeZeroAddEquiv F).symm k =
        k • (⟨1, SetLike.GradedOne.one_mem⟩ : MilnorKGroup F 0) := by
      ext; simp [degreeZeroAddEquiv_symm_apply_coe]
    change zeroEquiv (galoisSymbol F m hm 0 (toMilnorKGroupMod F 0 m
        ((degreeZeroAddEquiv F).symm k))) =
      milnorKGroupModZeroAddEquiv F m (toMilnorKGroupMod F 0 m ((degreeZeroAddEquiv F).symm k))
    rw [galoisSymbol_mk, milnorKGroupModZeroAddEquiv_mk, AddEquiv.apply_symm_apply, hyk,
      map_zsmul, map_zsmul, galoisSymbolUnmod_one_zero]
    have hval : zeroEquiv (TauCeti.ContinuousCohomology.degreeZeroClass (tateTwistRep F m 0)
        (PiTensorProduct.tprod (ZMod m) Fin.elim0) (fun g ↦ tateTwist_zero_smul F m g _)) = 1 :=
      (congrArg (tateTwistZeroAddEquiv F m)
        (TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := tateTwistRep F m 0)
          (PiTensorProduct.tprod (ZMod m) Fin.elim0) (fun g ↦ tateTwist_zero_smul F m g _))).trans
        (tateTwistZeroAddEquiv_tprod F m Fin.elim0)
    rw [hval, zsmul_eq_mul, mul_one]
  exact (Function.Bijective.of_comp_iff' zeroEquiv.bijective _).mp
    ((funext fun x ↦ DFunLike.congr_fun hcomp x :
      (zeroEquiv : continuousCohomology 0 (tateTwistRep F m 0) → ZMod m) ∘
        galoisSymbol F m hm 0 = milnorKGroupModZeroAddEquiv F m) ▸
      (milnorKGroupModZeroAddEquiv F m).bijective)

/-- **Degree-$1$ Kummer / Hilbert-90 base case (under standard Lean axioms)**: $h_{F, m, 1}$ is
bijective. -/
theorem galoisSymbol_one_bijective {F : Type u} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    Function.Bijective (galoisSymbol F m hm 1) := by
  let kummerAddEquiv : Additive (TauCeti.powerClassQuotient Fˣ m) ≃+
      TauCeti.ContCohomology.H1 (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m) :=
    { toFun q := Multiplicative.toAdd (TauCeti.kummerIso F m hm (Additive.toMul q))
      invFun c := Additive.ofMul ((TauCeti.kummerIso F m hm).symm (Multiplicative.ofAdd c))
      left_inv q := by dsimp only; rw [ofAdd_toAdd, MulEquiv.symm_apply_apply, ofMul_toMul]
      right_inv c := by dsimp only; rw [toMul_ofMul, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      map_add' q₁ q₂ := by rw [toMul_add, map_mul, toAdd_mul] }
  let e1 := TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
    (AbsoluteGaloisGroup F) (TauCeti.KummerCoeff F m)
  let baseEquiv := (milnorKGroupModOneAddEquiv F m).trans (kummerAddEquiv.trans e1)
  let f1 := TauCeti.ContinuousCohomology.coeffMap (tateTwistOneIso F m).inv 1
  have : IsIso f1 := Functor.map_isIso
    (TauCeti.ContinuousCohomology.continuousCohomologyFunctor ℤ (AbsoluteGaloisGroup F) 1)
    (tateTwistOneIso F m).inv
  have hEq : (galoisSymbol F m hm 1 : MilnorKGroupMod F 1 m → _) = f1 ∘ baseEquiv := by
    funext x; obtain ⟨y, rfl⟩ := toMilnorKGroupMod_surjective F 1 m x
    obtain ⟨u, rfl⟩ := (degreeOneAddEquiv F).surjective y
    rw [degreeOneAddEquiv_apply]
    change galoisSymbol F m hm 1 (toMilnorKGroupMod F 1 m (symbol₁ (Additive.toMul u))) =
      f1 (e1 (kummerAddEquiv (milnorKGroupModOneAddEquiv F m
        (toMilnorKGroupMod F 1 m (symbol₁ (Additive.toMul u))))))
    rw [galoisSymbol_mk, galoisSymbolUnmod_symbol₁, galoisSymbolDegOne_ofMul,
      TauCeti.explicitIso_kummerMap, milnorKGroupModOneAddEquiv_symbol₁]
    change f1 _ = f1 (e1 (Multiplicative.toAdd
      (TauCeti.kummerIso F m hm (QuotientGroup.mk (Additive.toMul u)))))
    rw [TauCeti.kummerIso_mk]
  exact hEq ▸ (ConcreteCategory.bijective_of_isIso f1).comp baseEquiv.bijective

end BaseCases

/-! ### Sharpness Counterexamples (under standard Lean axioms) (Necessity of `IsUnit (m : F)`) -/

section Sharpness

private theorem intDegree_pow {K : Type*} [Field K] {x : RatFunc K} (hx : x ≠ 0) :
    ∀ k : ℕ, (x ^ k).intDegree = (k : ℤ) * x.intDegree
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero k hx) hx, intDegree_pow hx k, Nat.cast_succ]
    ring

/-- For a prime $p$, the natural number $p$ is not invertible in $\mathbb{F}_p(t)$. -/
theorem not_isUnit_prime_ratFunc (p : ℕ) [Fact p.Prime] : ¬ IsUnit (p : RatFunc (ZMod p)) := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  rw [CharP.cast_eq_zero (RatFunc (ZMod p)) p]; exact not_isUnit_zero

/-- **Characteristic-$p$ vanishing (under standard Lean axioms)**:
$H_{\mathrm{cont}}^1(G_{\mathbb{F}_p(t)}, \mu_p^{\otimes 1})$ is `Subsingleton`. -/
theorem subsingleton_continuousCohomology_one_tateTwist_charP (p : ℕ) [Fact p.Prime] :
    Subsingleton (continuousCohomology 1 (tateTwistRep (RatFunc (ZMod p)) p 1)) := by
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have : Subsingleton (TauCeti.KummerCoeff (RatFunc (ZMod p)) p) :=
    TauCeti.subsingleton_kummerCoeff_of_charP
  have : Subsingleton (TateTwist (RatFunc (ZMod p)) p 1) :=
    (tateTwistOneAddEquiv (RatFunc (ZMod p)) p).toEquiv.subsingleton
  exact
    TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton
      (TateTwist (RatFunc (ZMod p)) p 1) 1

/-- **Nontriviality of $K_1^{\mathrm{M}}(\mathbb{F}_p(t)) / p$ (under standard Lean axioms)**: $t$
is not a $p$-th
power in $\mathbb{F}_p(t)^\times$. -/
theorem nontrivial_milnorKGroupMod_one_ratFunc_charP (p : ℕ) [Fact p.Prime] :
    Nontrivial (MilnorKGroupMod (RatFunc (ZMod p)) 1 p) := by
  have hX0 : (RatFunc.X : RatFunc (ZMod p)) ≠ 0 := fun h0 ↦ by
    have hdeg := congrArg RatFunc.intDegree h0
    rw [RatFunc.intDegree_X, RatFunc.intDegree_zero] at hdeg; exact one_ne_zero hdeg
  let xU : (RatFunc (ZMod p))ˣ := Units.mk0 RatFunc.X hX0
  refine ⟨⟨toMilnorKGroupMod (RatFunc (ZMod p)) 1 p (symbol₁ xU), 0, fun hzero ↦ ?_⟩⟩
  rw [toMilnorKGroupMod_eq_zero_iff] at hzero; obtain ⟨y, hy⟩ := hzero
  obtain ⟨u, rfl⟩ := (degreeOneAddEquiv (RatFunc (ZMod p))).surjective y
  rw [degreeOneAddEquiv_apply, ← symbol₁_pow] at hy
  have hpow : (Additive.toMul u) ^ p = xU := by
    have h' := congrArg (degreeOneAddEquiv (RatFunc (ZMod p))).symm hy
    rw [degreeOneAddEquiv_symm_symbol₁, degreeOneAddEquiv_symm_symbol₁] at h'
    exact Additive.ofMul.injective h'
  have hval : ((Additive.toMul u : (RatFunc (ZMod p))ˣ) : RatFunc (ZMod p)) ^ p = RatFunc.X := by
    simpa [xU] using congrArg Units.val hpow
  have hdeg := congrArg RatFunc.intDegree hval
  rw [intDegree_pow (Additive.toMul u).ne_zero p, RatFunc.intDegree_X] at hdeg
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨_, hdeg.symm⟩
  omega

/-- **Sharpness counterexample for `char F ∣ m` (under standard Lean axioms)**: no bijection
exists between
$K_1^{\mathrm{M}}(\mathbb{F}_p(t)) / p$ and
$H_{\mathrm{cont}}^1(G_{\mathbb{F}_p(t)}, \mu_p^{\otimes 1})$. -/
theorem not_exists_bijective_milnorKGroupMod_ratFunc_charP (p : ℕ) [Fact p.Prime] :
    ¬ ∃ φ : MilnorKGroupMod (RatFunc (ZMod p)) 1 p →
        continuousCohomology 1 (tateTwistRep (RatFunc (ZMod p)) p 1),
      Function.Bijective φ := fun ⟨_, hφ⟩ ↦ by
  have := subsingleton_continuousCohomology_one_tateTwist_charP p
  exact @not_subsingleton _ (nontrivial_milnorKGroupMod_one_ratFunc_charP p) hφ.1.subsingleton

/-- **Zero-modulus vanishing via Hilbert 90 (under standard Lean axioms)**:
`Subsingleton (continuousCohomology 1 (tateTwistRep F 0 1))` for every field $F$. -/
theorem subsingleton_continuousCohomology_one_tateTwist_zero (F : Type u) [Field F] :
    Subsingleton (continuousCohomology 1 (tateTwistRep F 0 1)) := by
  let inclEquiv : TauCeti.KummerCoeff F 0 ≃+ TauCeti.UnitsCoeff F :=
    AddEquiv.ofBijective (TauCeti.kummerCoeffIncl F 0)
      ⟨TauCeti.kummerCoeffIncl_injective F 0, fun u ↦ ⟨Additive.ofMul ⟨u.toMul, by simp⟩,
        Additive.toMul.injective (TauCeti.toMul_kummerCoeffIncl F 0 _)⟩⟩
  let e : tateTwistRep F 0 1 ≅
      TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F) :=
    (tateTwistOneIso F 0).trans (TauCeti.ofDiscreteModuleIso inclEquiv.toIntLinearEquiv
      (fun g x ↦ TauCeti.kummerCoeffIncl_equivariant F 0 g x))
  have : Subsingleton (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F))) :=
    (TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology
      (AbsoluteGaloisGroup F) (TauCeti.UnitsCoeff F)).symm.toEquiv.subsingleton
  exact TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso e 1

/-- Nontriviality of $K_1^{\mathrm{M}}(\mathbb{Q}) / 0$ (under standard Lean axioms) via $2 \in
\mathbb{Q}^\times$. -/
theorem nontrivial_milnorKGroupMod_one_rat_zero : Nontrivial (MilnorKGroupMod ℚ 1 0) := by
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨⟨toMilnorKGroupMod ℚ 1 0 (symbol₁ u2), 0, fun hzero ↦ ?_⟩⟩
  rw [toMilnorKGroupMod_eq_zero_iff] at hzero
  obtain ⟨y, hy⟩ := hzero; rw [zero_nsmul, ← symbol₁_one] at hy
  have hu : (1 : ℚˣ) = u2 := by
    have h' := congrArg (degreeOneAddEquiv ℚ).symm hy
    rw [degreeOneAddEquiv_symm_symbol₁, degreeOneAddEquiv_symm_symbol₁] at h'
    exact Additive.ofMul.injective h'
  have h12 : (1 : ℚ) = 2 := by simpa [u2] using congrArg Units.val hu
  norm_num at h12

/-- **Sharpness counterexample for $m = 0$ (under standard Lean axioms)**: no bijection exists
between
$K_1^{\mathrm{M}}(\mathbb{Q}) / 0$ and $H_{\mathrm{cont}}^1(G_{\mathbb{Q}}, \mu_0^{\otimes 1})$. -/
theorem not_exists_bijective_milnorKGroupMod_rat_zero :
    ¬ ∃ φ : MilnorKGroupMod ℚ 1 0 → continuousCohomology 1 (tateTwistRep ℚ 0 1),
      Function.Bijective φ := fun ⟨_, hφ⟩ ↦ by
  have := subsingleton_continuousCohomology_one_tateTwist_zero ℚ
  exact @not_subsingleton _ nontrivial_milnorKGroupMod_one_rat_zero hφ.1.subsingleton

end Sharpness

end PaperLib.MilnorKTheory
