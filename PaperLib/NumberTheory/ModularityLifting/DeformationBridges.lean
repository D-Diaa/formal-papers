module

public import PaperLib.NumberTheory.GaloisDeformation.TangentCohomology
public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Topology.Instances.ZMod

import PaperLib.NumberTheory.ModularityLifting.Patching

/-!
# Galois Deformation, $\mathfrak{sl}_2$ Adjoint, Patching, Eichler–Shimura, and Accumulation Bridges

Under standard Lean axioms, algebraic and topological bridges supporting modularity lifting,
Galois deformation
theory, Taylor–Wiles–Kisin patching, and eigenvarieties:
1. Mazur's $\Phi_p$ finiteness condition (`GaloisDeformation.SatisfiesMazurPhiP`) with finite-group
   and $\mathbb{Z}_p$ witnesses and the countable product separation witness.
2. Bridges between `ModularityLifting.BigImage` and `GaloisDeformation`: entrywise congruence
   kernel, equality with `kerAugmentationGL`, and functorial equivalences for framed lifts and
   unframed deformations.
3. $\mathfrak{sl}_2$ rank-$3$ coordinate equivalence, trace-zero dual-number lifts (fixed
   determinant and traceless coboundary equivalence), reduced patching isomorphism, generic-fiber
   base change, and Selmer/tangent vanishing transfer.
4. $2 \times 2$ Eichler–Shimura charpoly algebra (`Matrix.SatisfiesEichlerShimuraCharpoly`) with
   Cayley–Hamilton vanishing, trace/determinant extraction, conjugation invariance, unit-ness of
   $S$ on $\mathrm{GL}_2(R)$, and $\mathbb{Q}$-matrix witnesses.
5. Rigid-analytic local Zariski-density accumulation (`Topology.IsRigidAccumulationPoint`) with
   monotonicity, analytic/punctured closure, isolated/finite failure, and $\mathbb{Q}$ witnesses.

## Main declarations

- `GaloisDeformation.SatisfiesMazurPhiP`, `satisfiesMazurPhiP_iff_finite_continuousMonoidHom`,
  `satisfiesMazurPhiP_iff_open_ker`, `satisfiesMazurPhiP_of_finite`,
  `satisfiesMazurPhiP_padicInt`, `not_satisfiesMazurPhiP_pi_zmod`
- `Matrix.GeneralLinearGroup.mem_strictCongruenceKer_iff_sub_one_mem_ker`,
  `strictCongruenceKer_eq_kerAugmentationGL_of_ker_eq_maximalIdeal`,
  `GaloisDeformation.framedLiftAlongEquivFramedLift`,
  `areStrictlyEquivAlong_iff_areStrictlyEquivalent`, `unframedDeformationAlongEquivDeformation`
- `LieAlgebra.SpecialLinear.slTwoCoordLinearEquiv`, `finrank_sl_two`,
  `GaloisDeformation.tracelessAdjointLinearEquivSl`, `finrank_tracelessAdjointSubmodule_fin_two`,
  `Matrix.GeneralLinearGroup.det_infinitesimalLiftOfCocycle_eq_of_trace_zero`,
  `areStrictlyEquivAlong_infinitesimalLiftOfCocycle_iff_exists_sl`
- `AlgHom.patchingAlgEquivOfIsReduced`, `baseChangeAlgEquivOfPatching`,
  `isReduced_baseChange_of_algEquiv`, `eq_bot_of_injective_reducedTangent`,
  `eq_bot_of_injective_dualNumber_lift`, `eq_bot_of_baseChange_patching_injective_reducedTangent`
- `Matrix.SatisfiesEichlerShimuraCharpoly`, `eichlerShimura_sq_eq_zero`,
  `trace_eq_of_satisfiesEichlerShimuraCharpoly`, `det_eq_of_satisfiesEichlerShimuraCharpoly`,
  `satisfiesEichlerShimuraCharpoly_iff_trace_and_det`, `isUnit_heckeS_of_gl2_eichlerShimura`,
  `exists_satisfiesEichlerShimuraCharpoly`, `exists_not_satisfiesEichlerShimuraCharpoly`
- `Topology.IsRigidAccumulationPoint`, `IsRigidAccumulationPoint.mono`,
  `IsRigidAccumulationPoint.mem_closure_analytic`, `IsRigidAccumulationPoint.mem_closure_punctured`,
  `isRigidAccumulationPoint_rat_of_compl_finite`, `not_isRigidAccumulationPoint_rat_of_finite`,
  `exists_isRigidAccumulationPoint_rat`, `exists_not_isRigidAccumulationPoint_rat`
-/

@[expose] public section

open scoped TensorProduct MatrixGroups

/-! ### 1. Mazur's $\Phi_p$ finiteness condition -/

namespace GaloisDeformation

section MazurPhiP

/-- Mazur's $\Phi_p$ finiteness condition on a topological group $G$: for every open subgroup
$U \le G$, the set of continuous homomorphisms $U \to \mathrm{Multiplicative}(\mathbb{Z}/p
\mathbb{Z})$ (with discrete $\mathbb{Z}/p\mathbb{Z}$) is finite. -/
def SatisfiesMazurPhiP (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) →
    Finite {f : U →* Multiplicative (ZMod p) | Continuous f}

/-- Definitional unfolding of `GaloisDeformation.SatisfiesMazurPhiP`. -/
theorem satisfiesMazurPhiP_def (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] :
    SatisfiesMazurPhiP p G =
      (∀ U : Subgroup G, IsOpen (U : Set G) →
        Finite {f : U →* Multiplicative (ZMod p) | Continuous f}) := rfl

/-- Equivalence characterization of `GaloisDeformation.SatisfiesMazurPhiP`. -/
@[simp, grind =]
theorem satisfiesMazurPhiP_iff {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] :
    SatisfiesMazurPhiP p G ↔
      ∀ U : Subgroup G, IsOpen (U : Set G) →
        Finite {f : U →* Multiplicative (ZMod p) | Continuous f} := Iff.rfl

/-- `SatisfiesMazurPhiP` is equivalent to finiteness of
`ContinuousMonoidHom U (Multiplicative (ZMod p))` for every open subgroup $U \le G$. -/
theorem satisfiesMazurPhiP_iff_finite_continuousMonoidHom (p : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] :
    SatisfiesMazurPhiP p G ↔
      ∀ U : Subgroup G, IsOpen (U : Set G) →
        Finite (ContinuousMonoidHom U (Multiplicative (ZMod p))) :=
  forall₂_congr fun U _ ↦ (Equiv.mk
    (fun f : {f : U →* Multiplicative (ZMod p) | Continuous f} ↦ ContinuousMonoidHom.mk f.1 f.2)
    (fun f ↦ ⟨f.toMonoidHom, f.continuous_toFun⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)).finite_iff

/-- On a topological group $G$, continuity into discrete
$\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ is equivalent to openness of $\ker(f)$, giving
the open-kernel formulation of `SatisfiesMazurPhiP`. -/
theorem satisfiesMazurPhiP_iff_open_ker (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    SatisfiesMazurPhiP p G ↔
      ∀ U : Subgroup G, IsOpen (U : Set G) →
        Finite {f : U →* Multiplicative (ZMod p) | IsOpen (f.ker : Set U)} := by
  refine forall₂_congr fun U _ ↦ ?_
  have : IsTopologicalGroup U :=
    Topology.IsInducing.subtypeVal.isTopologicalGroup (SubgroupClass.subtype U)
  have : DiscreteTopology (Multiplicative (ZMod p)) :=
    inferInstanceAs (DiscreteTopology (ZMod p))
  have hset : {f : U →* Multiplicative (ZMod p) | Continuous f} =
      {f : U →* Multiplicative (ZMod p) | IsOpen (f.ker : Set U)} := by
    ext f; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hf ↦ (isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage hf,
      fun hker ↦ continuous_discrete_rng.mpr fun y ↦ ?_⟩
    by_cases hy : ∃ u : U, f u = y
    · rcases hy with ⟨u₀, hu₀⟩
      have hpre : f ⁻¹' {y} = (fun u : U ↦ u₀⁻¹ * u) ⁻¹' (f.ker : Set U) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
          MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, hu₀]
        exact eq_comm
      rw [hpre]; exact hker.preimage (continuous_const.mul continuous_id)
    · have hpre : f ⁻¹' {y} = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; exact fun h ↦ hy ⟨u, h⟩
      rw [hpre]; exact isOpen_empty
  rw [hset]

/-- Every finite topological group $G$ satisfies Mazur's $\Phi_p$ finiteness condition for every
$p \in \mathbb{N}$. -/
theorem satisfiesMazurPhiP_of_finite (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [Finite G] : SatisfiesMazurPhiP p G := by
  classical
  intro U _
  by_cases hp : p = 0
  · subst hp; have : Fintype U := Fintype.ofFinite U
    have : Subsingleton (U →* Multiplicative (ZMod 0)) := ⟨fun f g ↦ MonoidHom.ext fun u ↦ by
      have htriv : ∀ h : U →* Multiplicative (ZMod 0), h u = 1 := fun h ↦ by
        have hpow : (h u) ^ Fintype.card U = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
        simpa [toAdd_pow, nsmul_eq_mul] using (congrArg Multiplicative.toAdd hpow).trans toAdd_one
      exact (htriv f).trans (htriv g).symm⟩
    exact inferInstance
  · have : NeZero p := ⟨hp⟩
    have : Finite (U →* Multiplicative (ZMod p)) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    exact inferInstance

/-- The non-discrete profinite group $\mathrm{Multiplicative}(\mathbb{Z}_p)$ satisfies Mazur's
$\Phi_p$ finiteness condition for every prime $p$. -/
theorem satisfiesMazurPhiP_padicInt (p : ℕ) [hp : Fact p.Prime] :
    SatisfiesMazurPhiP p (Multiplicative ℤ_[p]) := by
  intro U hU; have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hU.mem_nhds U.one_mem : Multiplicative.ofAdd ⁻¹' (U : Set _) ∈ nhds (0 : ℤ_[p]))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt : (1 : ℝ) < p))
  have hspan : ∀ x : ℤ_[p], x ∈ Ideal.span {(p : ℤ_[p]) ^ k} → Multiplicative.ofAdd x ∈ U := by
    intro x hx
    have hxball : x ∈ Metric.ball (0 : ℤ_[p]) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      refine lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow x k).mpr hx) ?_
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
    exact hball hxball
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let q : U → ZMod (p ^ (k + 1)) := fun u ↦ PadicInt.toZModPow (k + 1) (Multiplicative.toAdd u.1)
  have hinj : Function.Injective (fun f : {f : U →* Multiplicative (ZMod p) | Continuous f} ↦
      fun r : Set.range q ↦ f.1 r.2.choose) := by
    intro f₁ f₂ h; apply Subtype.ext; apply MonoidHom.ext; intro u
    have hq : q u ∈ Set.range q := ⟨u, rfl⟩
    let u₀ : U := hq.choose
    have hdiff : Multiplicative.toAdd (u.1 * u₀.1⁻¹) ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, toAdd_mul, toAdd_inv, map_add, map_neg,
        add_neg_eq_zero]; exact hq.choose_spec.symm
    rcases Ideal.mem_span_singleton.mp hdiff with ⟨z, hz⟩
    let y : ℤ_[p] := (p : ℤ_[p]) ^ k * z
    let w : U := ⟨Multiplicative.ofAdd y, hspan y (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)⟩
    have hpow : w ^ p = u * u₀⁻¹ := by
      apply Subtype.ext; apply Multiplicative.toAdd.injective
      change p • y = Multiplicative.toAdd (u.1 * u₀.1⁻¹)
      rw [hz, nsmul_eq_mul]; dsimp only [y]; ring
    have hconst : ∀ f : U →* Multiplicative (ZMod p), f u = f u₀ := fun f ↦ by
      have hfp : f (w ^ p) = 1 := Multiplicative.toAdd.injective <| by
        rw [map_pow, toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hmul := map_mul f (u * u₀⁻¹) u₀
      rw [inv_mul_cancel_right, ← hpow, hfp, one_mul] at hmul; exact hmul
    rw [hconst f₁.1, hconst f₂.1]; exact congrFun h ⟨q u, hq⟩
  exact Finite.of_injective _ hinj

/-- Negative separation witness for `SatisfiesMazurPhiP`: the countable product
$\prod_{n \in \mathbb{N}} \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ with the product
topology fails Mazur's $\Phi_p$ condition whenever $\mathbb{Z}/p\mathbb{Z}$ is nontrivial. -/
theorem not_satisfiesMazurPhiP_pi_zmod (p : ℕ) [Nontrivial (ZMod p)] :
    ¬ SatisfiesMazurPhiP p (ℕ → Multiplicative (ZMod p)) := by
  intro hPhi; have hfin := hPhi ⊤ isOpen_univ
  let proj (k : ℕ) : {f : (⊤ : Subgroup (ℕ → Multiplicative (ZMod p))) →* Multiplicative (ZMod p) |
      Continuous f} :=
    ⟨(Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod p)) k).comp (Subgroup.subtype ⊤),
      (continuous_apply k).comp continuous_subtype_val⟩
  have hinj : Function.Injective proj := by
    classical
    intro j k hjk; by_contra hne
    have hval := congrArg (fun f : {f : (⊤ : Subgroup _) →* Multiplicative (ZMod p) |
        Continuous f} ↦ Multiplicative.toAdd (f.1 ⟨Pi.mulSingle j (Multiplicative.ofAdd 1),
        trivial⟩)) hjk
    simp only [proj, MonoidHom.comp_apply, Subgroup.coe_subtype, Pi.evalMonoidHom_apply,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hne), toAdd_ofAdd, toAdd_one] at hval
    exact one_ne_zero hval
  exact (Infinite.of_injective proj hinj).not_finite hfin

end MazurPhiP

end GaloisDeformation

/-! ### 2. Bridges between `ModularityLifting.BigImage` and `GaloisDeformation` -/

namespace Matrix.GeneralLinearGroup

section CongruenceKernelBridge

/-- An invertible matrix $u \in \mathrm{GL}_n(A)$ lies in `strictCongruenceKer n π` iff every entry
of $u - 1$ belongs to $\ker(\pi)$. -/
theorem mem_strictCongruenceKer_iff_sub_one_mem_ker {n A k : Type*} [DecidableEq n] [Fintype n]
    [CommRing A] [CommRing k] {π : A →+* k} {u : GL n A} :
    u ∈ strictCongruenceKer n π ↔
      ∀ i j, (u : Matrix n n A) i j - (1 : Matrix n n A) i j ∈ RingHom.ker π := by
  rw [mem_strictCongruenceKer_iff, Matrix.GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.GeneralLinearGroup.map_apply, RingHom.mem_ker, map_sub, sub_eq_zero]
  simp only [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
  split_ifs <;> simp

/-- Along the canonical augmentation $\pi_A : A \to F$ of `A : ArtinLocalAlg Λ F`,
`strictCongruenceKer` coincides with `GaloisDeformation.kerAugmentationGL`. -/
theorem strictCongruenceKer_augmentation_eq_kerAugmentationGL {Λ F : Type*} [CommRing Λ] [Field F]
    [Algebra Λ F] (n : Type*) [DecidableEq n] [Fintype n]
    (A : TauCeti.Deformation.ArtinLocalAlg Λ F) :
    strictCongruenceKer n A.augmentation.toRingHom = GaloisDeformation.kerAugmentationGL n A := by
  rw [strictCongruenceKer_def, GaloisDeformation.kerAugmentationGL_def]

/-- For any ring homomorphism $\pi : A \to k'$ from `A : ArtinLocalAlg Λ F` with
$\ker(\pi) = \mathfrak{m}_A$, `strictCongruenceKer n π = GaloisDeformation.kerAugmentationGL n A`.
-/
theorem strictCongruenceKer_eq_kerAugmentationGL_of_ker_eq_maximalIdeal {Λ F : Type*} [CommRing Λ]
    [Field F] [Algebra Λ F] (n : Type*) [DecidableEq n] [Fintype n]
    (A : TauCeti.Deformation.ArtinLocalAlg Λ F) {k' : Type*} [CommRing k']
    (π : A.obj.left →+* k') (hker : RingHom.ker π = IsLocalRing.maximalIdeal A.obj.left) :
    strictCongruenceKer n π = GaloisDeformation.kerAugmentationGL n A := by
  ext u
  rw [mem_strictCongruenceKer_iff_sub_one_mem_ker, hker,
    GaloisDeformation.mem_kerAugmentationGL_iff]

end CongruenceKernelBridge

end Matrix.GeneralLinearGroup

namespace GaloisDeformation

section BigImageBridge

open TauCeti.Deformation

variable {Λ : Type*} [CommRing Λ] {k : Type*} [Field k] [Algebra Λ k]
  {G : Type*} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

/-- Equivalence identifying `Matrix.GeneralLinearGroup.FramedLiftAlong` along the augmentation of
`A : ArtinLocalAlg Λ k` with `GaloisDeformation.FramedLift`. -/
def framedLiftAlongEquivFramedLift (ρ₀ : G →* GL n k) (A : ArtinLocalAlg Λ k) :
    Matrix.GeneralLinearGroup.FramedLiftAlong (A.augmentation : A.obj.left →+* k) ρ₀ ≃
      FramedLift ρ₀ A where
  toFun ρ := ⟨ρ.1, ρ.2.map_apply⟩
  invFun ρ := ⟨ρ.hom, Matrix.GeneralLinearGroup.isFramedLiftAlong_iff.mpr ρ.augmentation_map⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `GaloisDeformation.framedLiftAlongEquivFramedLift`. -/
theorem framedLiftAlongEquivFramedLift_def (ρ₀ : G →* GL n k) (A : ArtinLocalAlg Λ k)
    (ρ : Matrix.GeneralLinearGroup.FramedLiftAlong (A.augmentation : A.obj.left →+* k) ρ₀) :
    framedLiftAlongEquivFramedLift ρ₀ A ρ = ⟨ρ.1, ρ.2.map_apply⟩ := rfl

/-- The underlying homomorphism of `framedLiftAlongEquivFramedLift ρ₀ A ρ` is `ρ.1`. -/
@[simp, grind =]
theorem framedLiftAlongEquivFramedLift_apply_hom (ρ₀ : G →* GL n k) (A : ArtinLocalAlg Λ k)
    (ρ : Matrix.GeneralLinearGroup.FramedLiftAlong (A.augmentation : A.obj.left →+* k) ρ₀) :
    (framedLiftAlongEquivFramedLift ρ₀ A ρ).hom = ρ.1 := rfl

/-- The underlying homomorphism of `(framedLiftAlongEquivFramedLift ρ₀ A).symm ρ` is `ρ.hom`. -/
@[simp, grind =]
theorem framedLiftAlongEquivFramedLift_symm_apply_val (ρ₀ : G →* GL n k) (A : ArtinLocalAlg Λ k)
    (ρ : FramedLift ρ₀ A) :
    ((framedLiftAlongEquivFramedLift ρ₀ A).symm ρ).1 = ρ.hom := rfl

/-- `framedLiftAlongEquivFramedLift` intertwines `pushforwardFramedLiftAlong` with
`GaloisDeformation.FramedLift.map`. -/
theorem framedLiftAlongEquivFramedLift_pushforward (ρ₀ : G →* GL n k)
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hπ : (B.augmentation : B.obj.left →+* k).comp (f.hom.left.hom : A.obj.left →+* B.obj.left) =
        (A.augmentation : A.obj.left →+* k) :=
      congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f))
    (ρ : Matrix.GeneralLinearGroup.FramedLiftAlong (A.augmentation : A.obj.left →+* k) ρ₀) :
    framedLiftAlongEquivFramedLift ρ₀ B
        (Matrix.GeneralLinearGroup.pushforwardFramedLiftAlong
          (f.hom.left.hom : A.obj.left →+* B.obj.left) hπ ρ) =
      FramedLift.map f (framedLiftAlongEquivFramedLift ρ₀ A ρ) := by
  apply FramedLift.ext; apply MonoidHom.ext; intro g
  rw [framedLiftAlongEquivFramedLift_apply_hom,
    Matrix.GeneralLinearGroup.coe_pushforwardFramedLiftAlong_apply, FramedLift.map_hom_apply,
    framedLiftAlongEquivFramedLift_apply_hom]
  rfl

/-- Strict equivalence in `ModularityLifting.BigImage` coincides with
`GaloisDeformation.AreStrictlyEquivalent` under `framedLiftAlongEquivFramedLift`. -/
theorem areStrictlyEquivAlong_iff_areStrictlyEquivalent {ρ₀ : G →* GL n k}
    {A : ArtinLocalAlg Λ k}
    {ρ₁ ρ₂ : Matrix.GeneralLinearGroup.FramedLiftAlong (A.augmentation : A.obj.left →+* k) ρ₀} :
    Matrix.GeneralLinearGroup.AreStrictlyEquivAlong (A.augmentation : A.obj.left →+* k) ρ₁.1 ρ₂.1 ↔
      AreStrictlyEquivalent
        (framedLiftAlongEquivFramedLift ρ₀ A ρ₁)
        (framedLiftAlongEquivFramedLift ρ₀ A ρ₂) := by
  rw [Matrix.GeneralLinearGroup.areStrictlyEquivAlong_iff, areStrictlyEquivalent_iff]
  refine ⟨fun ⟨u, hu, hconj⟩ ↦
      ⟨⟨u, mem_kerAugmentationGL_iff_map.mpr
        (Matrix.GeneralLinearGroup.mem_strictCongruenceKer_iff.mp hu)⟩,
        FramedLift.ext (MonoidHom.ext fun g ↦ ?_)⟩,
    fun ⟨u, hu⟩ ↦
      ⟨u.1, Matrix.GeneralLinearGroup.mem_strictCongruenceKer_iff.mpr
        (mem_kerAugmentationGL_iff_map.mp u.2), MonoidHom.ext fun g ↦ ?_⟩⟩
  · rw [FramedLift.smul_hom_apply, framedLiftAlongEquivFramedLift_apply_hom,
      framedLiftAlongEquivFramedLift_apply_hom, hconj, Matrix.GeneralLinearGroup.conjRep_apply]
  · have hg := congrArg (fun ρ : FramedLift ρ₀ A ↦ ρ.hom g) hu
    rw [FramedLift.smul_hom_apply] at hg; exact hg.symm

/-- Equivalence identifying `Matrix.GeneralLinearGroup.UnframedDeformationAlong` along the
augmentation of `A : ArtinLocalAlg Λ k` with `GaloisDeformation.Deformation`. -/
def unframedDeformationAlongEquivDeformation (ρ₀ : G →* GL n k) (A : ArtinLocalAlg Λ k) :
    Matrix.GeneralLinearGroup.UnframedDeformationAlong (A.augmentation : A.obj.left →+* k) ρ₀ ≃
      Deformation ρ₀ A where
  toFun := Quotient.map' (framedLiftAlongEquivFramedLift ρ₀ A) fun _ _ h ↦
    strictEquivSetoid_rel.mpr (areStrictlyEquivAlong_iff_areStrictlyEquivalent.mp
      (Matrix.GeneralLinearGroup.strictEquivAlongSetoid_rel.mp h))
  invFun := Quotient.map' (framedLiftAlongEquivFramedLift ρ₀ A).symm fun _ _ h ↦
    Matrix.GeneralLinearGroup.strictEquivAlongSetoid_rel.mpr
      (areStrictlyEquivAlong_iff_areStrictlyEquivalent.mpr (strictEquivSetoid_rel.mp h))
  left_inv x := by
    obtain ⟨ρ, rfl⟩ := Matrix.GeneralLinearGroup.UnframedDeformationAlong.mk_surjective x; rfl
  right_inv x := by obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective x; rw [Deformation.mk_def]; rfl

/-- Action of `unframedDeformationAlongEquivDeformation ρ₀ A` on a quotient class. -/
@[simp, grind =]
theorem unframedDeformationAlongEquivDeformation_mk (ρ₀ : G →* GL n k) (A : ArtinLocalAlg Λ k)
    (ρ : Matrix.GeneralLinearGroup.FramedLiftAlong (A.augmentation : A.obj.left →+* k) ρ₀) :
    unframedDeformationAlongEquivDeformation ρ₀ A
        (Matrix.GeneralLinearGroup.UnframedDeformationAlong.mk ρ) =
      Deformation.mk (framedLiftAlongEquivFramedLift ρ₀ A ρ) := by rw [Deformation.mk_def]; rfl

/-- Action of the inverse of `unframedDeformationAlongEquivDeformation ρ₀ A` on a quotient class. -/
@[simp, grind =]
theorem unframedDeformationAlongEquivDeformation_symm_mk (ρ₀ : G →* GL n k)
    (A : ArtinLocalAlg Λ k) (ρ : FramedLift ρ₀ A) :
    (unframedDeformationAlongEquivDeformation ρ₀ A).symm (Deformation.mk ρ) =
      Matrix.GeneralLinearGroup.UnframedDeformationAlong.mk
        ((framedLiftAlongEquivFramedLift ρ₀ A).symm ρ) := by rw [Deformation.mk_def]; rfl

/-- `unframedDeformationAlongEquivDeformation` intertwines `pushforwardDeformationAlong` with
`GaloisDeformation.Deformation.map`. -/
theorem unframedDeformationAlongEquivDeformation_pushforward (ρ₀ : G →* GL n k)
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hπ : (B.augmentation : B.obj.left →+* k).comp (f.hom.left.hom : A.obj.left →+* B.obj.left) =
        (A.augmentation : A.obj.left →+* k) :=
      congrArg AlgHom.toRingHom (ArtinLocalAlg.augmentation_comp f))
    (x : Matrix.GeneralLinearGroup.UnframedDeformationAlong
      (A.augmentation : A.obj.left →+* k) ρ₀) :
    unframedDeformationAlongEquivDeformation ρ₀ B
        (Matrix.GeneralLinearGroup.pushforwardDeformationAlong
          (f.hom.left.hom : A.obj.left →+* B.obj.left) hπ x) =
      Deformation.map f (unframedDeformationAlongEquivDeformation ρ₀ A x) := by
  obtain ⟨ρ, rfl⟩ := Matrix.GeneralLinearGroup.UnframedDeformationAlong.mk_surjective x
  rw [Matrix.GeneralLinearGroup.pushforwardDeformationAlong_mk,
    unframedDeformationAlongEquivDeformation_mk, unframedDeformationAlongEquivDeformation_mk,
    Deformation.map_mk, framedLiftAlongEquivFramedLift_pushforward]

end BigImageBridge

end GaloisDeformation

/-! ### 3. $\mathfrak{sl}_2$ trace-zero adjoint module, trace-zero lifts, and Selmer vanishing -/

namespace LieAlgebra.SpecialLinear

section SlTwo

/-- Explicit $E$-linear coordinate equivalence $\mathfrak{sl}_2(E) \simeq_E E^3$ sending a
trace-zero $2 \times 2$ matrix $X$ to $(X_{0,0}, X_{0,1}, X_{1,0})$, with inverse
$(a, b, c) \mapsto \begin{pmatrix} a & b \\ c & -a \end{pmatrix}$. -/
def slTwoCoordLinearEquiv (E : Type*) [CommRing E] :
    sl (Fin 2) E ≃ₗ[E] (Fin 3 → E) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v :=
    ⟨Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then v 0 else v 1) else (if j = 0 then v 2 else -v 0),
     LinearMap.mem_ker.mpr (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])⟩
  left_inv X := by
    ext i j
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have hx : Matrix.trace X.1 = 0 := X.2
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hx
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, one_ne_zero, ↓reduceIte,
        Matrix.cons_val_zero]
      exact (eq_neg_of_add_eq_zero_right htr).symm
  right_inv v := by ext i; fin_cases i <;> simp

/-- Forward coordinate extraction of `slTwoCoordLinearEquiv E`. -/
@[simp, grind =]
theorem slTwoCoordLinearEquiv_apply (E : Type*) [CommRing E] (X : sl (Fin 2) E) :
    slTwoCoordLinearEquiv E X = ![X.1 0 0, X.1 0 1, X.1 1 0] := rfl

/-- Inverse matrix reconstruction of `slTwoCoordLinearEquiv E`. -/
@[simp, grind =]
theorem slTwoCoordLinearEquiv_symm_apply (E : Type*) [CommRing E] (v : Fin 3 → E) :
    ((slTwoCoordLinearEquiv E).symm v).1 =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then v 0 else v 1) else (if j = 0 then v 2 else -v 0) := rfl

/-- Over any commutative ring $E$ satisfying the strong rank condition, $\mathfrak{sl}_2(E)$ has
$E$-rank $3$. -/
theorem finrank_sl_two (E : Type*) [CommRing E] [StrongRankCondition E] :
    Module.finrank E (sl (Fin 2) E) = 3 := by
  rw [(slTwoCoordLinearEquiv E).finrank_eq, Module.finrank_fin_fun]

end SlTwo

end LieAlgebra.SpecialLinear

namespace GaloisDeformation

section TracelessAdjointRank

variable {E G n : Type*} [CommRing E] [Monoid G] [DecidableEq n] [Fintype n]

/-- Canonical $E$-linear equivalence between `GaloisDeformation.tracelessAdjointSubmodule ρ₀` and
`LieAlgebra.SpecialLinear.sl n E`. -/
def tracelessAdjointLinearEquivSl (ρ₀ : G →* GL n E) :
    tracelessAdjointSubmodule ρ₀ ≃ₗ[E] LieAlgebra.SpecialLinear.sl n E where
  toFun x := ⟨x.1.toMatrix, LinearMap.mem_ker.mpr x.2⟩
  invFun X := ⟨⟨X.1⟩, LinearMap.mem_ker.mp X.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying matrix of `tracelessAdjointLinearEquivSl ρ₀ x`. -/
@[simp, grind =]
theorem tracelessAdjointLinearEquivSl_apply (ρ₀ : G →* GL n E)
    (x : tracelessAdjointSubmodule ρ₀) :
    (tracelessAdjointLinearEquivSl ρ₀ x).1 = x.1.toMatrix := rfl

/-- Underlying matrix of `(tracelessAdjointLinearEquivSl ρ₀).symm X`. -/
@[simp, grind =]
theorem tracelessAdjointLinearEquivSl_symm_apply (ρ₀ : G →* GL n E)
    (X : LieAlgebra.SpecialLinear.sl n E) :
    ((tracelessAdjointLinearEquivSl ρ₀).symm X).1.toMatrix = X.1 := rfl

/-- Over any commutative ring $E$ satisfying the strong rank condition, the trace-zero adjoint
module $\mathrm{Ad}^0(\rho_0)$ of $\rho_0 : G \to \mathrm{GL}_2(E)$ has $E$-rank $3$. -/
theorem finrank_tracelessAdjointSubmodule_fin_two [StrongRankCondition E]
    (ρ₀ : G →* GL (Fin 2) E) :
    Module.finrank E (tracelessAdjointSubmodule ρ₀) = 3 := by
  rw [(tracelessAdjointLinearEquivSl ρ₀).finrank_eq, LieAlgebra.SpecialLinear.finrank_sl_two]

end TracelessAdjointRank

end GaloisDeformation

namespace Matrix.GeneralLinearGroup

section TraceZeroDualNumberLift

variable {n E G : Type*} [DecidableEq n] [Fintype n] [CommRing E] [Monoid G]

/-- An infinitesimal cocycle lift `infinitesimalLiftOfCocycle hc` preserves determinant at $g \in G$
whenever $\mathrm{tr}(c(g)) = 0$: $\det((I_n + \varepsilon c(g))\rho_0(g)) = \det(\rho_0(g))$ in
`DualNumber E`. -/
theorem det_infinitesimalLiftOfCocycle_eq_of_trace_zero {ρ₀ : G →* GL n E}
    {c : G → Matrix n n E} (hc : IsAdjointCocycle ρ₀ c) {g : G} (htr : (c g).trace = 0) :
    ((infinitesimalLiftOfCocycle hc g : GL n (DualNumber E)) : Matrix n n (DualNumber E)).det =
      algebraMap E (DualNumber E) ((ρ₀ g : Matrix n n E).det) := by
  rw [TrivSqZeroExt.algebraMap_eq_inl]
  exact (det_infinitesimalLiftOfCocycle_eq_inl_iff hc g).mpr htr

/-- Over a commutative ring $E$ in which $2$ is a unit, two $\mathrm{GL}_2(E[\varepsilon])$-cocycle
lifts are strictly equivalent along $\mathrm{fst} : E[\varepsilon] \to E$ if and only if
$c_2 - c_1$ is a coboundary for a *trace-zero* matrix $Y \in \mathfrak{sl}_2(E)$. -/
theorem areStrictlyEquivAlong_infinitesimalLiftOfCocycle_iff_exists_sl
    {ρ₀ : G →* GL (Fin 2) E} {c₁ c₂ : G → Matrix (Fin 2) (Fin 2) E}
    (hc₁ : IsAdjointCocycle ρ₀ c₁) (hc₂ : IsAdjointCocycle ρ₀ c₂) (h2 : IsUnit (2 : E)) :
    AreStrictlyEquivAlong (TrivSqZeroExt.fstHom E E E : DualNumber E →+* E)
        (infinitesimalLiftOfCocycle hc₁) (infinitesimalLiftOfCocycle hc₂) ↔
      ∃ Y : LieAlgebra.SpecialLinear.sl (Fin 2) E,
        ∀ g, c₂ g - c₁ g =
          (ρ₀ g : Matrix (Fin 2) (Fin 2) E) * Y.1 * (↑(ρ₀ g)⁻¹ : Matrix (Fin 2) (Fin 2) E) -
            Y.1 := by
  rw [areStrictlyEquivAlong_fstHom_infinitesimalLiftOfCocycle_iff hc₁ hc₂,
    areAdjointCohomologous_iff]
  refine ⟨fun ⟨Y, hY⟩ ↦ ?_, fun ⟨Y, hY⟩ ↦ ⟨Y.1, hY⟩⟩
  obtain ⟨u2, hu2⟩ := h2
  let a : E := ((u2⁻¹ : Eˣ) : E) * Y.trace
  let Y₀ : Matrix (Fin 2) (Fin 2) E := Y - Matrix.scalar (Fin 2) a
  have htr : Y₀.trace = 0 := by
    have h2a : (2 : E) * a = Y.trace := by
      dsimp only [a]; rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]
    have hsc : (Matrix.scalar (Fin 2) a).trace = (2 : E) * a := by simp [Matrix.trace, two_mul]
    rw [Matrix.trace_sub, hsc, h2a, sub_self]
  refine ⟨⟨Y₀, LinearMap.mem_ker.mpr htr⟩, fun g ↦ ?_⟩
  have hcomm : (ρ₀ g : Matrix (Fin 2) (Fin 2) E) * Matrix.scalar (Fin 2) a *
      (↑(ρ₀ g)⁻¹ : Matrix (Fin 2) (Fin 2) E) = Matrix.scalar (Fin 2) a := by
    rw [Matrix.mul_assoc, Matrix.scalar_comm a (fun b ↦ mul_comm a b), ← Matrix.mul_assoc,
      Units.mul_inv, Matrix.one_mul]
  change c₂ g - c₁ g =
    (ρ₀ g : Matrix (Fin 2) (Fin 2) E) * (Y - Matrix.scalar (Fin 2) a) *
      (↑(ρ₀ g)⁻¹ : Matrix (Fin 2) (Fin 2) E) - (Y - Matrix.scalar (Fin 2) a)
  rw [Matrix.mul_sub, Matrix.sub_mul, hcomm, hY g]; abel

end TraceZeroDualNumberLift

end Matrix.GeneralLinearGroup

namespace AlgHom

section PatchingAndBaseChange

variable {O R_inf R T M_inf M : Type*} [CommRing O] [CommRing R_inf] [CommRing R] [CommRing T]
variable [IsReduced T] [Algebra O R_inf] [Algebra O R] [Algebra O T]
variable [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Finite R_inf M_inf]
variable [AddCommGroup M] [Module T M] [IsReduced R]
variable (π : R_inf →ₐ[O] R) (hπ : Function.Surjective π)
variable (φ : R →ₐ[O] T) (hφ : Function.Surjective φ)
variable (hann : (Module.annihilator R_inf M_inf).map π.toRingHom ≤ nilradical R)
variable (ι : (M_inf ⧸ (RingHom.ker π.toRingHom • (⊤ : Submodule R_inf M_inf))) →+ M)
variable (hι : Function.Injective ι)
variable (hintertwine : ∀ (x : R_inf) (m : M_inf),
  ι (Submodule.Quotient.mk (x • m)) = φ (π x) • ι (Submodule.Quotient.mk m))

/-- When $R$ is reduced (`[IsReduced R]`), the Taylor–Wiles–Kisin patching surjection
$\varphi : R \twoheadrightarrow \mathbb{T}$ is an $\mathcal{O}$-algebra isomorphism
$R \simeq_{\mathcal{O}} \mathbb{T}$. -/
noncomputable def patchingAlgEquivOfIsReduced : R ≃ₐ[O] T :=
  AlgEquiv.ofBijective φ ⟨(RingHom.injective_iff_ker_eq_bot (f := φ.toRingHom)).mpr (by
    rw [patching_ker_eq_nilradical π hπ φ hann ι hι hintertwine, nilradical_eq_zero,
      Ideal.zero_eq_bot]), hφ⟩

/-- Forward evaluation of `patchingAlgEquivOfIsReduced` agrees with `φ`. -/
@[simp, grind =]
theorem patchingAlgEquivOfIsReduced_apply (r : R) :
    patchingAlgEquivOfIsReduced π hπ φ hφ hann ι hι hintertwine r = φ r := rfl

/-- Inverse evaluation of `patchingAlgEquivOfIsReduced` on `φ r` recovers `r`. -/
@[simp, grind =]
theorem patchingAlgEquivOfIsReduced_symm_apply (r : R) :
    (patchingAlgEquivOfIsReduced π hπ φ hφ hann ι hι hintertwine).symm (φ r) = r :=
  (patchingAlgEquivOfIsReduced π hπ φ hφ hann ι hι hintertwine).symm_apply_eq.mpr rfl

end PatchingAndBaseChange

section BaseChange

variable {O R T : Type*} [CommRing O] [CommRing R] [CommRing T] [Algebra O R] [Algebra O T]
variable (E : Type*) [CommRing E] [Algebra O E]

/-- Generic-fiber base-change isomorphism $E \otimes_{\mathcal{O}} R \simeq_E
E \otimes_{\mathcal{O}} \mathbb{T}$ induced by $e : R \simeq_{\mathcal{O}} \mathbb{T}$. -/
noncomputable def baseChangeAlgEquivOfPatching (e : R ≃ₐ[O] T) : (E ⊗[O] R) ≃ₐ[E] (E ⊗[O] T) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e

/-- Definitional unfolding of `AlgHom.baseChangeAlgEquivOfPatching`. -/
theorem baseChangeAlgEquivOfPatching_def (e : R ≃ₐ[O] T) :
    baseChangeAlgEquivOfPatching E e =
      Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e := rfl

/-- Forward action of `baseChangeAlgEquivOfPatching E e` on pure tensors. -/
@[simp, grind =]
theorem baseChangeAlgEquivOfPatching_tmul (e : R ≃ₐ[O] T) (a : E) (r : R) :
    baseChangeAlgEquivOfPatching E e (a ⊗ₜ[O] r) = a ⊗ₜ[O] (e r) := rfl

/-- Inverse action of `baseChangeAlgEquivOfPatching E e` on pure tensors. -/
@[simp, grind =]
theorem baseChangeAlgEquivOfPatching_symm_tmul (e : R ≃ₐ[O] T) (a : E) (t : T) :
    (baseChangeAlgEquivOfPatching E e).symm (a ⊗ₜ[O] t) = a ⊗ₜ[O] (e.symm t) := rfl

/-- If $e : R \simeq_{\mathcal{O}} \mathbb{T}$ with $\mathbb{T}$ reduced and $E$ a fraction ring
of $\mathcal{O}$, then the generic-fiber algebra $E \otimes_{\mathcal{O}} R$ is reduced. -/
theorem isReduced_baseChange_of_algEquiv [IsReduced T] [IsFractionRing O E] (e : R ≃ₐ[O] T) :
    IsReduced (E ⊗[O] R) :=
  isReduced_of_injective (baseChangeAlgEquivOfPatching E e).toRingHom
    (baseChangeAlgEquivOfPatching E e).injective

end BaseChange

section SelmerVanishing

/-- **Reduced-tangent Selmer subspace vanishing**: over a field $E$, any $E$-subspace $S \le M$
injecting $E$-linearly into `(RingHom.ker x.toRingHom).ReducedTangent E` for a reduced
finite-dimensional commutative $E$-algebra $A$ equals $\bot$. -/
theorem eq_bot_of_injective_reducedTangent {E A M : Type*} [Field E] [CommRing A] [Algebra E A]
    [FiniteDimensional E A] [IsReduced A] [AddCommGroup M] [Module E M] (x : A →ₐ[E] E)
    (S : Submodule E M) (f : S →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E)
    (hf : Function.Injective f) : S = ⊥ :=
  have : Subsingleton S := subsingleton_of_injective_reducedTangent x f hf
  (Submodule.eq_bot_iff S).mpr fun m hm ↦ congrArg Subtype.val (Subsingleton.elim ⟨m, hm⟩ 0)

/-- **Dual-number lift Selmer subspace vanishing**: over a field $E$, any $E$-subspace $S \le M$
injecting into the $E[\varepsilon]$-algebra lifts of $x : A \to_E E$ on a reduced
finite-dimensional commutative $E$-algebra $A$ equals $\bot$. -/
theorem eq_bot_of_injective_dualNumber_lift {E A M : Type*} [Field E] [CommRing A] [Algebra E A]
    [FiniteDimensional E A] [IsReduced A] [AddCommGroup M] [Module E M] (x : A →ₐ[E] E)
    (S : Submodule E M)
    (f : S → {xTilde : A →ₐ[E] DualNumber E // (TrivSqZeroExt.fstHom E E E).comp xTilde = x})
    (hf : Function.Injective f) : S = ⊥ :=
  have : Subsingleton S := subsingleton_of_injective_dualNumber_lift x f hf
  (Submodule.eq_bot_iff S).mpr fun m hm ↦ congrArg Subtype.val (Subsingleton.elim ⟨m, hm⟩ 0)

/-- **End-to-end patching-to-Selmer vanishing transfer**: if $e : R \simeq_{\mathcal{O}} \mathbb{T}$
identifies $R$ with a module-finite reduced $\mathcal{O}$-algebra $\mathbb{T}$, $E$ is a fraction
field of $\mathcal{O}$, and an $E$-subspace $S \le M$ injects $E$-linearly into the reduced tangent
space of $E \otimes_{\mathcal{O}} R$ at $x : E \otimes_{\mathcal{O}} R \to_E E$, then $S = \bot$. -/
theorem eq_bot_of_baseChange_patching_injective_reducedTangent {O E R T M : Type*}
    [CommRing O] [Field E] [Algebra O E] [IsFractionRing O E] [CommRing R] [Algebra O R]
    [CommRing T] [Algebra O T] [IsReduced T] [Module.Finite O T] [AddCommGroup M] [Module E M]
    (e : R ≃ₐ[O] T) (x : (E ⊗[O] R) →ₐ[E] E) (S : Submodule E M)
    (f : S →ₗ[E] (RingHom.ker x.toRingHom).ReducedTangent E) (hf : Function.Injective f) :
    S = ⊥ := by
  have : IsReduced (E ⊗[O] R) := isReduced_baseChange_of_algEquiv E e
  have : Module.Finite O R := Module.Finite.equiv e.symm.toLinearEquiv
  have : FiniteDimensional E (E ⊗[O] R) := inferInstance
  exact eq_bot_of_injective_reducedTangent x S f hf

end SelmerVanishing

end AlgHom

/-! ### 4. $2 \times 2$ Eichler–Shimura characteristic-polynomial algebra -/

namespace Matrix

section EichlerShimura

variable {R : Type*} [CommRing R]

/-- Unramified $2 \times 2$ Eichler–Shimura characteristic-polynomial relation: $M \in M_2(R)$ has
characteristic polynomial $X^2 - T X + q S$. -/
def SatisfiesEichlerShimuraCharpoly (M : Matrix (Fin 2) (Fin 2) R) (T q S : R) : Prop :=
  M.charpoly = Polynomial.X ^ 2 - Polynomial.C T * Polynomial.X + Polynomial.C (q * S)

/-- Definitional unfolding of `Matrix.SatisfiesEichlerShimuraCharpoly`. -/
theorem satisfiesEichlerShimuraCharpoly_def (M : Matrix (Fin 2) (Fin 2) R) (T q S : R) :
    SatisfiesEichlerShimuraCharpoly M T q S =
      (M.charpoly = Polynomial.X ^ 2 - Polynomial.C T * Polynomial.X + Polynomial.C (q * S)) := rfl

/-- Equivalence characterization of `Matrix.SatisfiesEichlerShimuraCharpoly`. -/
@[simp, grind =]
theorem satisfiesEichlerShimuraCharpoly_iff {M : Matrix (Fin 2) (Fin 2) R} {T q S : R} :
    SatisfiesEichlerShimuraCharpoly M T q S ↔
      M.charpoly = Polynomial.X ^ 2 - Polynomial.C T * Polynomial.X + Polynomial.C (q * S) :=
  Iff.rfl

/-- Cayley–Hamilton elimination for `Matrix.SatisfiesEichlerShimuraCharpoly`:
$M^2 - T \cdot M + (q S) \cdot I_2 = 0$ in $M_2(R)$. -/
theorem eichlerShimura_sq_eq_zero {M : Matrix (Fin 2) (Fin 2) R} {T q S : R}
    (h : SatisfiesEichlerShimuraCharpoly M T q S) :
    M ^ 2 - T • M + (q * S) • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  have hch := Matrix.aeval_self_charpoly M; rw [h] at hch
  simpa only [map_add, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_mul,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← mul_smul] using hch

/-- Trace extraction from `Matrix.SatisfiesEichlerShimuraCharpoly`: $\mathrm{tr}(M) = T$. -/
theorem trace_eq_of_satisfiesEichlerShimuraCharpoly {M : Matrix (Fin 2) (Fin 2) R} {T q S : R}
    (h : SatisfiesEichlerShimuraCharpoly M T q S) : M.trace = T := by
  by_cases hnt : Nontrivial R
  · rw [satisfiesEichlerShimuraCharpoly_iff, Matrix.charpoly_fin_two M] at h
    have h1 := congrArg (fun p ↦ p.coeff 1) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, Polynomial.coeff_C_of_ne_zero Nat.one_ne_zero,
      show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_one, zero_sub, add_zero] at h1
    exact neg_injective h1
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt; exact Subsingleton.elim _ _

/-- Determinant extraction from `Matrix.SatisfiesEichlerShimuraCharpoly`: $\det(M) = q S$. -/
theorem det_eq_of_satisfiesEichlerShimuraCharpoly {M : Matrix (Fin 2) (Fin 2) R} {T q S : R}
    (h : SatisfiesEichlerShimuraCharpoly M T q S) : M.det = q * S := by
  by_cases hnt : Nontrivial R
  · rw [satisfiesEichlerShimuraCharpoly_iff, Matrix.charpoly_fin_two M] at h
    have h0 := congrArg (fun p ↦ p.coeff 0) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
      show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, sub_zero, zero_add] at h0
    exact h0
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt; exact Subsingleton.elim _ _

/-- Complete trace-determinant characterization of `Matrix.SatisfiesEichlerShimuraCharpoly`. -/
theorem satisfiesEichlerShimuraCharpoly_iff_trace_and_det {M : Matrix (Fin 2) (Fin 2) R}
    {T q S : R} : SatisfiesEichlerShimuraCharpoly M T q S ↔ M.trace = T ∧ M.det = q * S := by
  refine ⟨fun h ↦ ⟨trace_eq_of_satisfiesEichlerShimuraCharpoly h,
      det_eq_of_satisfiesEichlerShimuraCharpoly h⟩, fun ⟨htr, hdet⟩ ↦ ?_⟩
  by_cases hnt : Nontrivial R
  · rw [satisfiesEichlerShimuraCharpoly_iff, Matrix.charpoly_fin_two, htr, hdet]
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt; exact Subsingleton.elim _ _

/-- Conjugation invariance of `Matrix.SatisfiesEichlerShimuraCharpoly` under $\mathrm{GL}_2(R)$. -/
theorem satisfiesEichlerShimuraCharpoly_conj_iff (u : GL (Fin 2) R)
    (M : Matrix (Fin 2) (Fin 2) R) (T q S : R) :
    SatisfiesEichlerShimuraCharpoly
        ((u : Matrix (Fin 2) (Fin 2) R) * M * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R)) T q S ↔
      SatisfiesEichlerShimuraCharpoly M T q S := by
  rw [satisfiesEichlerShimuraCharpoly_iff_trace_and_det,
    satisfiesEichlerShimuraCharpoly_iff_trace_and_det]
  have htr : ((u : Matrix (Fin 2) (Fin 2) R) * M * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R)).trace =
      M.trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hdet : ((u : Matrix (Fin 2) (Fin 2) R) * M * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R)).det =
      M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm ((u : Matrix (Fin 2) (Fin 2) R).det),
      ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, one_mul]
  rw [htr, hdet]

/-- If $g \in \mathrm{GL}_2(R)$ satisfies `Matrix.SatisfiesEichlerShimuraCharpoly` with parameters
$(T, q, S)$, then $S$ is a unit in $R$. -/
theorem isUnit_heckeS_of_gl2_eichlerShimura (g : GL (Fin 2) R) {T q S : R}
    (h : SatisfiesEichlerShimuraCharpoly (g : Matrix (Fin 2) (Fin 2) R) T q S) : IsUnit S :=
  isUnit_of_mul_isUnit_right
    (det_eq_of_satisfiesEichlerShimuraCharpoly h ▸ (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)

/-- Positive witness for `Matrix.SatisfiesEichlerShimuraCharpoly` over $\mathbb{Q}$ using
$\mathrm{diag}(2, 3)$ with $(T, q, S) = (5, 3, 2)$. -/
theorem exists_satisfiesEichlerShimuraCharpoly :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℚ) (T q S : ℚ),
      IsUnit M.det ∧ M 0 0 ≠ M 1 1 ∧ SatisfiesEichlerShimuraCharpoly M T q S := by
  refine ⟨Matrix.diagonal ![2, 3], 5, 3, 2, isUnit_iff_ne_zero.mpr (by simp), by simp, ?_⟩
  rw [satisfiesEichlerShimuraCharpoly_iff_trace_and_det]
  exact ⟨by simp [Matrix.trace]; norm_num, by simp; norm_num⟩

/-- Negative separation witness for `Matrix.SatisfiesEichlerShimuraCharpoly` over $\mathbb{Q}$:
the identity matrix $I_2$ has trace $2 \ne 0$. -/
theorem exists_not_satisfiesEichlerShimuraCharpoly :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℚ) (T q S : ℚ),
      IsUnit M.det ∧ ¬ SatisfiesEichlerShimuraCharpoly M T q S := by
  refine ⟨1, 0, 1, 1, by simp, fun h ↦ ?_⟩
  have htr := trace_eq_of_satisfiesEichlerShimuraCharpoly h; simp [Matrix.trace] at htr

end EichlerShimura

end Matrix

/-! ### 5. Rigid-analytic local Zariski-density accumulation topology -/

namespace Topology

section RigidAccumulation

variable {P : Type*}

/-- Rigid-analytic local Zariski-density accumulation: $X \subseteq P$ accumulates at $z \in P$
relative to `analyticTop` and `zariskiTop` if every `analyticTop`-open neighborhood $U$ of $z$
contains an `analyticTop`-open neighborhood $V \subseteq U$ of $z$ in which $X \cap V$ is dense for
the subspace topology induced by `zariskiTop`. -/
def IsRigidAccumulationPoint (analyticTop zariskiTop : TopologicalSpace P)
    (X : Set P) (z : P) : Prop :=
  ∀ U : Set P, @IsOpen P analyticTop U → z ∈ U →
    ∃ V : Set P, V ⊆ U ∧ @IsOpen P analyticTop V ∧ z ∈ V ∧
      @Dense V (@TopologicalSpace.induced V P Subtype.val zariskiTop) {v : V | v.1 ∈ X}

/-- Definitional unfolding of `Topology.IsRigidAccumulationPoint`. -/
theorem isRigidAccumulationPoint_def (analyticTop zariskiTop : TopologicalSpace P)
    (X : Set P) (z : P) :
    IsRigidAccumulationPoint analyticTop zariskiTop X z =
      (∀ U : Set P, @IsOpen P analyticTop U → z ∈ U →
        ∃ V : Set P, V ⊆ U ∧ @IsOpen P analyticTop V ∧ z ∈ V ∧
          @Dense V (@TopologicalSpace.induced V P Subtype.val zariskiTop) {v : V | v.1 ∈ X}) := rfl

/-- Equivalence characterization of `Topology.IsRigidAccumulationPoint`. -/
@[simp, grind =]
theorem isRigidAccumulationPoint_iff {analyticTop zariskiTop : TopologicalSpace P}
    {X : Set P} {z : P} :
    IsRigidAccumulationPoint analyticTop zariskiTop X z ↔
      ∀ U : Set P, @IsOpen P analyticTop U → z ∈ U →
        ∃ V : Set P, V ⊆ U ∧ @IsOpen P analyticTop V ∧ z ∈ V ∧
          @Dense V (@TopologicalSpace.induced V P Subtype.val zariskiTop) {v : V | v.1 ∈ X} :=
  Iff.rfl

section RigidProps
variable {analyticTop zariskiTop : TopologicalSpace P} {X Y : Set P} {z : P}

/-- Monotonicity of `Topology.IsRigidAccumulationPoint` in the accumulating subset. -/
theorem IsRigidAccumulationPoint.mono (hXY : X ⊆ Y)
    (hacc : IsRigidAccumulationPoint analyticTop zariskiTop X z) :
    IsRigidAccumulationPoint analyticTop zariskiTop Y z := fun U hU hzU ↦
  let ⟨V, hVU, hVopen, hzV, hdense⟩ := hacc U hU hzU
  ⟨V, hVU, hVopen, hzV, @Dense.mono V (@TopologicalSpace.induced V P Subtype.val zariskiTop) _ _
    (fun _ hv ↦ hXY hv) hdense⟩

/-- Every rigid-analytic accumulation point of $X$ lies in the analytic closure of $X$. -/
theorem IsRigidAccumulationPoint.mem_closure_analytic
    (hacc : IsRigidAccumulationPoint analyticTop zariskiTop X z) :
    z ∈ @closure P analyticTop X := by
  let _ : TopologicalSpace P := analyticTop; rw [mem_closure_iff]
  intro U hU hzU; obtain ⟨V, hVU, _, hzV, hdense⟩ := hacc U hU hzU
  let zSub : TopologicalSpace V := @TopologicalSpace.induced V P Subtype.val zariskiTop
  obtain ⟨v, _, hvX⟩ := (@dense_iff_inter_open V zSub _).mp hdense Set.univ
    (@isOpen_univ V zSub) ⟨⟨z, hzV⟩, trivial⟩
  exact ⟨v.1, hVU v.2, hvX⟩

/-- If $X$ rigid-accumulates at $z$, $\{z\}$ is Zariski-closed, and $\{z\}$ is not analytically
open, then $z$ lies in the punctured analytic closure of $X \setminus \{z\}$. -/
theorem IsRigidAccumulationPoint.mem_closure_punctured
    (hacc : IsRigidAccumulationPoint analyticTop zariskiTop X z)
    (hclosed : @IsClosed P zariskiTop {z}) (hnot_open : ¬ @IsOpen P analyticTop {z}) :
    z ∈ @closure P analyticTop (X \ {z}) := by
  let _ : TopologicalSpace P := analyticTop; rw [mem_closure_iff]
  intro U hU hzU; obtain ⟨V, hVU, hVopen, hzV, hdense⟩ := hacc U hU hzU
  let zSub : TopologicalSpace V := @TopologicalSpace.induced V P Subtype.val zariskiTop
  have hne : ({v : V | v.1 ≠ z} : Set V).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hVeq : V = {z} := Set.Subset.antisymm
      (fun x hx ↦ by by_contra hxz; exact Set.notMem_empty (⟨x, hx⟩ : V) (hemp ▸ hxz))
      (Set.singleton_subset_iff.mpr hzV)
    exact hnot_open (hVeq ▸ hVopen)
  have hopenW : @IsOpen V zSub {v : V | v.1 ≠ z} :=
    @isOpen_induced _ _ zariskiTop Subtype.val {z}ᶜ (@IsClosed.isOpen_compl _ zariskiTop _ hclosed)
  obtain ⟨v, hvW, hvX⟩ := (@dense_iff_inter_open V zSub _).mp hdense _ hopenW hne
  exact ⟨v.1, hVU v.2, hvX, hvW⟩

/-- If $z$ is analytically isolated and $z \notin X$, then $X$ does not rigid-accumulate at $z$. -/
theorem not_isRigidAccumulationPoint_of_isOpen_singleton
    (hopen : @IsOpen P analyticTop {z}) (hzX : z ∉ X) :
    ¬ IsRigidAccumulationPoint analyticTop zariskiTop X z := fun hacc ↦ by
  let _ : TopologicalSpace P := analyticTop
  obtain ⟨y, hyz, hyX⟩ := mem_closure_iff.mp hacc.mem_closure_analytic {z} hopen rfl
  exact hzX (Set.mem_singleton_iff.mp hyz ▸ hyX)

/-- Relative to `TopologicalSpace.cofinite`, a finite subset $X$ cannot rigid-accumulate at any
point $z$ whose `analyticTop`-open neighborhoods are all infinite. -/
theorem not_isRigidAccumulationPoint_cofinite_of_finite
    (hfin : X.Finite) (hinf : ∀ V : Set P, @IsOpen P analyticTop V → z ∈ V → V.Infinite) :
    ¬ IsRigidAccumulationPoint analyticTop TopologicalSpace.cofinite X z := fun hacc ↦ by
  obtain ⟨V, _, hVopen, hzV, hdense⟩ := hacc Set.univ (@isOpen_univ P analyticTop) trivial
  let zSub : TopologicalSpace V :=
    @TopologicalSpace.induced V P Subtype.val TopologicalSpace.cofinite
  have hW_open : @IsOpen V zSub {v : V | v.1 ∉ X} :=
    @isOpen_induced V P TopologicalSpace.cofinite Subtype.val Xᶜ
      (fun _ ↦ by simpa only [compl_compl] using hfin)
  obtain ⟨y, hyV, hyX⟩ := ((hinf V hVopen hzV).sdiff hfin).nonempty
  obtain ⟨v, hvNotX, hvX⟩ := (@dense_iff_inter_open V zSub _).mp hdense _ hW_open ⟨⟨y, hyV⟩, hyX⟩
  exact hvNotX hvX

end RigidProps

private theorem infinite_of_isOpen_rat_nonempty {U : Set ℚ} (hU : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  obtain ⟨z, hz⟩ := hne; obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr0
  refine Set.infinite_of_injective_forall_mem
    (fun (i j : ℕ) (h : z + 1 / ((n : ℚ) + i + 1) = z + 1 / ((n : ℚ) + j + 1)) ↦ by
      have h1 : (((n : ℚ) + i + 1))⁻¹ = (((n : ℚ) + j + 1))⁻¹ := by
        simpa only [one_div] using add_left_cancel h
      exact_mod_cast add_left_cancel (add_right_cancel (inv_injective h1)))
    fun (k : ℕ) ↦ hball ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← Rat.norm_cast_real, Real.norm_eq_abs]
  push_cast; rw [abs_of_pos (by positivity)]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn

/-- The Euclidean metric topology on $\mathbb{Q}$ is distinct from `TopologicalSpace.cofinite`. -/
theorem euclideanTop_ne_cofinite_rat :
    (inferInstance : TopologicalSpace ℚ) ≠ TopologicalSpace.cofinite := fun heq ↦ by
  have hball : @IsOpen ℚ TopologicalSpace.cofinite (Metric.ball 0 1) := heq ▸ Metric.isOpen_ball
  apply Set.Infinite.not_finite _ (hball ⟨0, Metric.mem_ball_self zero_lt_one⟩)
  refine Set.infinite_of_injective_forall_mem
    (fun (m n : ℕ) (h : (m + 1 : ℚ) = n + 1) ↦ by exact_mod_cast add_right_cancel h)
    fun (n : ℕ) ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, ← Rat.norm_cast_real, Real.norm_eq_abs]
  push_cast; rw [abs_of_nonneg (by positivity)]; linarith

/-- Every cofinite subset $X \subseteq \mathbb{Q}$ rigid-accumulates at every $z \in \mathbb{Q}$
for the Euclidean analytic topology vs `TopologicalSpace.cofinite`. -/
theorem isRigidAccumulationPoint_rat_of_compl_finite {X : Set ℚ} (hfin : Xᶜ.Finite) (z : ℚ) :
    IsRigidAccumulationPoint (inferInstance : TopologicalSpace ℚ) TopologicalSpace.cofinite X z :=
  fun U hU hzU ↦ ⟨U, Set.Subset.rfl, hU, hzU,
    (@dense_iff_inter_open U
        (@TopologicalSpace.induced U ℚ Subtype.val TopologicalSpace.cofinite) _).mpr
      fun W hW ⟨u₀, hu₀W⟩ ↦ by
        obtain ⟨W₀, hW₀, rfl⟩ :=
          (@isOpen_induced_iff U ℚ TopologicalSpace.cofinite W Subtype.val).mp hW
        obtain ⟨q, hqU, hqnot⟩ := ((infinite_of_isOpen_rat_nonempty hU ⟨z, hzU⟩).sdiff
          ((hW₀ ⟨u₀.1, hu₀W⟩).union hfin)).nonempty
        rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not, Set.mem_compl_iff, not_not] at hqnot
        exact ⟨⟨q, hqU⟩, hqnot.1, hqnot.2⟩⟩

/-- Every finite subset $X \subseteq \mathbb{Q}$ fails to rigid-accumulate at any $z \in \mathbb{Q}$
for the Euclidean analytic topology vs `TopologicalSpace.cofinite`. -/
theorem not_isRigidAccumulationPoint_rat_of_finite {X : Set ℚ} (hfin : X.Finite) (z : ℚ) :
    ¬ IsRigidAccumulationPoint (inferInstance : TopologicalSpace ℚ) TopologicalSpace.cofinite X z :=
  not_isRigidAccumulationPoint_cofinite_of_finite hfin
    fun _ hV hzV ↦ infinite_of_isOpen_rat_nonempty hV ⟨z, hzV⟩

/-- Positive witness for `Topology.IsRigidAccumulationPoint` on $\mathbb{Q}$ with distinct
Euclidean and cofinite Zariski topologies at $0 \notin \{0\}^c$. -/
theorem exists_isRigidAccumulationPoint_rat :
    ∃ (aTop zTop : TopologicalSpace ℚ) (X : Set ℚ) (z : ℚ),
      aTop ≠ zTop ∧ z ∉ X ∧ IsRigidAccumulationPoint aTop zTop X z :=
  ⟨inferInstance, TopologicalSpace.cofinite, {0}ᶜ, 0, euclideanTop_ne_cofinite_rat,
    by simp, isRigidAccumulationPoint_rat_of_compl_finite (by simp) 0⟩

/-- Negative witness for `Topology.IsRigidAccumulationPoint` on $\mathbb{Q}$: the finite singleton
$\{0\}$ contains $0$ yet fails to rigid-accumulate at $0$. -/
theorem exists_not_isRigidAccumulationPoint_rat :
    ∃ (aTop zTop : TopologicalSpace ℚ) (X : Set ℚ) (z : ℚ),
      z ∈ X ∧ ¬ IsRigidAccumulationPoint aTop zTop X z :=
  ⟨inferInstance, TopologicalSpace.cofinite, {0}, 0, Set.mem_singleton 0,
    not_isRigidAccumulationPoint_rat_of_finite (Set.finite_singleton 0) 0⟩

end RigidAccumulation

end Topology
