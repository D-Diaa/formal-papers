module

public import PaperLib.AlgebraicTopology.ToricTopology.MomentAngle
public import PaperLib.Topology.BorsukUlam.AntipodalSphere
public import TauCeti.Topology.Circle.AddCircle

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Group.AddChar
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Characteristic Maps, Unimodular Nonsingularity, and Free Torus and Small-Cover Actions

For $F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$ and simplicial complexes, we develop
coordinate-nonsingular homomorphisms, face restrictions and unimodular splitting, induced torus and
sign-group homomorphisms, isotropy--freeness and algebraic criteria, Davis--Januszkiewicz and
Buchstaber--Panov nonsingularity theorems, compact Hausdorff small-cover quotient coverings, and
$\mathbb{C}P^2$, weighted $(2, 1, 1)$, and $\mathbb{R}P^2$ witnesses.

## Main declarations
- `Pi.classicalSingle`, `MonoidHom.IsCoordNonsingular`, `AddMonoidHom.IsAddCoordNonsingular`,
  `LinearMap.zeroExtend`, `LinearMap.faceRestrict`, `LinearMap.IsUnimodularlySplit`,
  `PreAbstractSimplicialComplex.IsUnimodularlySplit`,
  `AbstractSimplicialComplex.IsUnimodularlySplit`: coordinate-nonsingularity and face splitting.
- `LinearMap.addTorusHom`, `LinearMap.circleTorusHom`, `LinearMap.intUnitsHom`: induced torus and
  sign-group homomorphisms; `TopologicalSpace.smallCover`, `TopologicalSpace.smallCoverProj`,
  `TopologicalSpace.isQuotientCoveringMap_smallCoverProj`: small-cover quotient coverings.
- `TopologicalSpace.isCancelSMul_ker_momentAngleComplex_iff_isCoordNonsingular`,
  `TopologicalSpace.isCancelSMul_ker_realMomentAngleComplex_iff_isCoordNonsingular`,
  `LinearMap.ker_addTorusHom_inf_piCoord_finset_eq_bot_iff`,
  `TopologicalSpace.isCancelSMul_ker_circleTorusHom_momentAngleComplex_iff`,
  `TopologicalSpace.cp2StdCharMap`, `TopologicalSpace.weightedCp2CharMap`,
  `TopologicalSpace.rp2StdMod2CharMap`: freeness criteria and concrete `Fin 3` witnesses.
-/
@[expose] public section

namespace Pi
/-- Single-coordinate vector supported at `i : ι` without a `[DecidableEq ι]` binder. -/
noncomputable def classicalSingle {ι α : Type*} [Zero α] (i : ι) (x : α) : ι → α :=
  @Pi.single ι (fun _ ↦ α) _ (Classical.decEq ι) i x

/-- Definitional unfolding of `Pi.classicalSingle`. -/
lemma classicalSingle_def {ι α : Type*} [Zero α] (i : ι) (x : α) :
    classicalSingle i x = @Pi.single ι (fun _ ↦ α) _ (Classical.decEq ι) i x := rfl

/-- When `[DecidableEq ι]` is available, `Pi.classicalSingle` agrees with `Pi.single`. -/
theorem classicalSingle_eq_single {ι α : Type*} [Zero α] [DecidableEq ι] (i : ι) (x : α) :
    classicalSingle i x = Pi.single i x := by
  ext j; rw [classicalSingle_def]; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Evaluating `Pi.classicalSingle i x` at coordinate `i` returns `x`. -/
@[simp, grind =] lemma classicalSingle_eq_same {ι α : Type*} [Zero α] (i : ι) (x : α) :
    classicalSingle i x i = x := by classical rw [classicalSingle_eq_single, Pi.single_eq_same]

/-- Evaluating `Pi.classicalSingle i x` at `j ≠ i` returns `0`. -/
@[simp, grind =] lemma classicalSingle_eq_of_ne {ι α : Type*} [Zero α] {i j : ι} (h : j ≠ i)
    (x : α) : classicalSingle i x j = 0 := by
  classical rw [classicalSingle_eq_single, Pi.single_eq_of_ne h]

/-- `Pi.classicalSingle i 0` is the zero function. -/
@[simp, grind =] lemma classicalSingle_zero {ι α : Type*} [Zero α] (i : ι) :
    classicalSingle i (0 : α) = 0 := by classical rw [classicalSingle_eq_single, Pi.single_zero]

/-- Every finitely indexed function $u : \iota \to R$ decomposes as $\sum_{i \in \iota} u_i e_i$. -/
theorem eq_sum_classicalSingle {ι R : Type*} [Fintype ι] [Semiring R] (u : ι → R) :
    u = ∑ i : ι, u i • classicalSingle i (1 : R) := by
  classical ext j; simp [classicalSingle_eq_single, Pi.single_apply]
end Pi
namespace MonoidHom
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {H : Type*} [Group H]
/-- Coordinate-nonsingularity $\ker \Theta \cap G^{(S)} = \{1\}$ for all $S \in F$. -/
@[to_additive AddMonoidHom.IsAddCoordNonsingular
  /-- Additive coordinate-nonsingularity $\ker \Theta \cap A^{(S)} = \{0\}$ for all $S \in F$. -/]
def IsCoordNonsingular (Θ : (∀ i, G i) →* H) (F : LowerSet (Set ι)) : Prop :=
  ∀ S ∈ F, Θ.ker ⊓ Subgroup.piCoord G S = ⊥

/-- Definitional unfolding of `MonoidHom.IsCoordNonsingular`. -/
@[to_additive AddMonoidHom.isAddCoordNonsingular_def
  /-- Definitional unfolding of `AddMonoidHom.IsAddCoordNonsingular`. -/]
lemma isCoordNonsingular_def (Θ : (∀ i, G i) →* H) (F : LowerSet (Set ι)) :
    Θ.IsCoordNonsingular F = ∀ S ∈ F, Θ.ker ⊓ Subgroup.piCoord G S = ⊥ := rfl

/-- Characterization of `MonoidHom.IsCoordNonsingular` via coordinate subgroup intersections. -/
@[to_additive (attr := grind =) AddMonoidHom.isAddCoordNonsingular_iff
  /-- Characterization of `AddMonoidHom.IsAddCoordNonsingular` via coordinate subgroups. -/]
theorem isCoordNonsingular_iff {Θ : (∀ i, G i) →* H} {F : LowerSet (Set ι)} :
    Θ.IsCoordNonsingular F ↔ ∀ S ∈ F, Θ.ker ⊓ Subgroup.piCoord G S = ⊥ := Iff.rfl

/-- Coordinate-nonsingularity is antitone in $F$. -/
@[to_additive /-- Additive coordinate-nonsingularity is antitone in $F$. -/]
theorem IsCoordNonsingular.mono {Θ : (∀ i, G i) →* H} {F₁ F₂ : LowerSet (Set ι)} (hF : F₁ ≤ F₂)
    (h : Θ.IsCoordNonsingular F₂) : Θ.IsCoordNonsingular F₁ := fun S hS ↦ h S (hF hS)

/-- Coordinate-nonsingularity transfers across domain and target group isomorphisms. -/
@[to_additive AddMonoidHom.isAddCoordNonsingular_congr
  /-- Additive coordinate-nonsingularity transfers across domain and target isomorphisms. -/]
theorem isCoordNonsingular_congr {G' : ι → Type*} [∀ i, Group (G' i)] {H' : Type*} [Group H']
    (eG : ∀ i, G' i ≃* G i) (eH : H ≃* H') (Θ : (∀ i, G i) →* H) (F : LowerSet (Set ι)) :
    ((eH.toMonoidHom.comp Θ).comp (MulEquiv.piCongrRight eG).toMonoidHom).IsCoordNonsingular F ↔
      Θ.IsCoordNonsingular F := by
  refine ⟨fun h S hS ↦ Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg ↦ ?_,
    fun h S hS ↦ Subgroup.eq_bot_iff_forall _ |>.mpr fun g' hg' ↦ ?_⟩
  · obtain ⟨hker, hcoord⟩ := Subgroup.mem_inf.mp hg; let g' := (MulEquiv.piCongrRight eG).symm g
    have hg'_ker : g' ∈ ((eH.toMonoidHom.comp Θ).comp (MulEquiv.piCongrRight eG).toMonoidHom).ker :=
      by simpa [MonoidHom.mem_ker, g'] using hker
    have hg'_coord : g' ∈ Subgroup.piCoord G' S := Subgroup.mem_piCoord_iff.mpr fun i hi ↦ by
      change (eG i).symm (g i) = 1; rw [(Subgroup.mem_piCoord_iff.mp hcoord) i hi, map_one]
    simpa [g'] using congrArg (MulEquiv.piCongrRight eG)
      ((Subgroup.eq_bot_iff_forall _).mp (h S hS) g' (Subgroup.mem_inf.mpr ⟨hg'_ker, hg'_coord⟩))
  · obtain ⟨hker, hcoord⟩ := Subgroup.mem_inf.mp hg'
    have hg_ker : MulEquiv.piCongrRight eG g' ∈ Θ.ker := by
      rw [MonoidHom.mem_ker] at hker ⊢; exact eH.injective (hker.trans (map_one _).symm)
    have hg_coord : MulEquiv.piCongrRight eG g' ∈ Subgroup.piCoord G S :=
      Subgroup.mem_piCoord_iff.mpr fun i hi ↦ by
        change eG i (g' i) = 1; rw [(Subgroup.mem_piCoord_iff.mp hcoord) i hi, map_one]
    exact (MulEquiv.piCongrRight eG).injective (((Subgroup.eq_bot_iff_forall _).mp (h S hS) _
      (Subgroup.mem_inf.mpr ⟨hg_ker, hg_coord⟩)).trans (map_one _).symm)
end MonoidHom
namespace LinearMap
/-- Zero-extension linear map $R^S \to R^\iota$ extending $u \in R^S$ by $0$ outside $S$. -/
noncomputable def zeroExtend (R : Type*) [Semiring R] {ι : Type*} (S : Set ι) :
    (S → R) →ₗ[R] (ι → R) where
  toFun u i := @dite _ (i ∈ S) (Classical.propDecidable _) (fun h ↦ u ⟨i, h⟩) (fun _ ↦ 0)
  map_add' _ _ := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  map_smul' _ _ := by ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Definitional unfolding of `LinearMap.zeroExtend`. -/
lemma zeroExtend_def (R : Type*) [Semiring R] {ι : Type*} (S : Set ι) (u : S → R) (i : ι) :
    zeroExtend R S u i =
      @dite _ (i ∈ S) (Classical.propDecidable _) (fun h ↦ u ⟨i, h⟩) (fun _ ↦ 0) := rfl
section ZeroExtend
variable {ι R : Type*} [Semiring R]
/-- Evaluating `LinearMap.zeroExtend R S u` at $i \in S$ recovers $u(i)$. -/
@[simp, grind =] lemma zeroExtend_apply_mem {S : Set ι} (u : S → R) {i : ι} (hi : i ∈ S) :
    zeroExtend R S u i = u ⟨i, hi⟩ := by rw [zeroExtend_def]; simp [hi]

/-- Evaluating `LinearMap.zeroExtend R S u` at $i \notin S$ returns $0$. -/
@[simp, grind =] lemma zeroExtend_apply_notMem {S : Set ι} (u : S → R) {i : ι} (hi : i ∉ S) :
    zeroExtend R S u i = 0 := by rw [zeroExtend_def]; simp [hi]

/-- `LinearMap.zeroExtend R S` maps `Pi.classicalSingle i r` to `Pi.classicalSingle i.1 r`. -/
@[simp, grind =] lemma zeroExtend_classicalSingle (S : Set ι) (i : S) (r : R) :
    zeroExtend R S (Pi.classicalSingle i r) = Pi.classicalSingle i.1 r := by
  ext j; by_cases hj : j ∈ S
  · rw [zeroExtend_apply_mem _ hj]; by_cases hji : (⟨j, hj⟩ : S) = i
    · subst hji; simp
    · rw [Pi.classicalSingle_eq_of_ne hji,
        Pi.classicalSingle_eq_of_ne (fun h ↦ hji (Subtype.ext h))]
  · rw [zeroExtend_apply_notMem _ hj, Pi.classicalSingle_eq_of_ne (fun h : j = i.1 ↦ hj (h ▸ i.2))]
end ZeroExtend
section FaceRestrict
variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
/-- Face restriction $\Lambda_S : R^S \to M$ of $\Lambda : R^\iota \to M$ via zero-extension. -/
noncomputable def faceRestrict (Λ : (ι → R) →ₗ[R] M) (S : Set ι) : (S → R) →ₗ[R] M :=
  Λ.comp (zeroExtend R S)

/-- Definitional unfolding of `LinearMap.faceRestrict`. -/
lemma faceRestrict_def (Λ : (ι → R) →ₗ[R] M) (S : Set ι) :
    Λ.faceRestrict S = Λ.comp (zeroExtend R S) := rfl

/-- Pointwise evaluation of `LinearMap.faceRestrict`. -/
lemma faceRestrict_apply (Λ : (ι → R) →ₗ[R] M) (S : Set ι) (u : S → R) :
    Λ.faceRestrict S u = Λ (zeroExtend R S u) := rfl

/-- `Λ.faceRestrict S` evaluates on `Pi.classicalSingle i r` via `Λ (Pi.classicalSingle i.1 r)`. -/
@[simp, grind =] lemma faceRestrict_classicalSingle (Λ : (ι → R) →ₗ[R] M) (S : Set ι) (i : S)
    (r : R) : Λ.faceRestrict S (Pi.classicalSingle i r) = Λ (Pi.classicalSingle i.1 r) := by
  rw [faceRestrict_apply, zeroExtend_classicalSingle]

/-- For $\sigma \subseteq \iota$, $\Lambda_\sigma(u) = \sum_{i \in \sigma} u_i \Lambda(e_i)$. -/
theorem faceRestrict_apply_eq_sum (Λ : (ι → R) →ₗ[R] M) (σ : Finset ι) (u : σ → R) :
    Λ.faceRestrict σ u = ∑ i : σ, u i • Λ (Pi.classicalSingle i.1 1) := by
  conv_lhs => rw [Pi.eq_sum_classicalSingle u, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, faceRestrict_classicalSingle]

/-- Restricting any linear map $\Lambda$ to the empty face gives the zero linear map. -/
@[simp, grind =] theorem faceRestrict_empty (Λ : (ι → R) →ₗ[R] M) :
    Λ.faceRestrict (∅ : Set ι) = 0 := LinearMap.ext fun u ↦ by
  rw [faceRestrict_apply, show zeroExtend R (∅ : Set ι) u = 0 by ext i; simp, map_zero]; rfl

/-- Post-composition of a linear map commutes with `LinearMap.faceRestrict`. -/
@[simp, grind =] theorem comp_faceRestrict {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (Λ : (ι → R) →ₗ[R] M) (S : Set ι) :
    f.comp (Λ.faceRestrict S) = (f.comp Λ).faceRestrict S := by ext; rfl

/-- Left-invertibility of $\Lambda_T$ passes to subsets $S \subseteq T$. -/
theorem exists_leftInverse_faceRestrict_of_subset {Λ : (ι → R) →ₗ[R] M} {S T : Set ι} (hST : S ⊆ T)
    (hT : ∃ r : M →ₗ[R] (T → R), r.comp (Λ.faceRestrict T) = LinearMap.id) :
    ∃ r : M →ₗ[R] (S → R), r.comp (Λ.faceRestrict S) = LinearMap.id := by
  obtain ⟨rT, hrT⟩ := hT; let incl : (S → R) →ₗ[R] (T → R) := zeroExtend R {j : T | j.1 ∈ S} ∘ₗ
    (LinearEquiv.funCongrLeft R R ⟨fun j : {j : T | j.1 ∈ S} ↦ ⟨j.1.1, j.2⟩,
      fun i : S ↦ ⟨⟨i.1, hST i.2⟩, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).toLinearMap
  let proj : (T → R) →ₗ[R] (S → R) :=
    { toFun := fun v i ↦ v ⟨i.1, hST i.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨proj ∘ₗ rT, LinearMap.ext fun u ↦ ?_⟩
  have h_ext : zeroExtend R T (incl u) = zeroExtend R S u := by
    ext i; simp only [incl, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.funCongrLeft_apply]; by_cases hiT : i ∈ T
    · rw [zeroExtend_apply_mem _ hiT]; by_cases hiS : i ∈ S
      · rw [zeroExtend_apply_mem _ (show (⟨i, hiT⟩ : T) ∈ {j : T | j.1 ∈ S} from hiS),
          zeroExtend_apply_mem _ hiS]; rfl
      · rw [zeroExtend_apply_notMem _ (show (⟨i, hiT⟩ : T) ∉ {j : T | j.1 ∈ S} from hiS),
          zeroExtend_apply_notMem _ hiS]
    · rw [zeroExtend_apply_notMem _ hiT, zeroExtend_apply_notMem _ (fun h ↦ hiT (hST h))]
  have h1 : Λ.faceRestrict S u = Λ.faceRestrict T (incl u) := by
    rw [faceRestrict_apply, faceRestrict_apply, h_ext]
  have h2 : rT (Λ.faceRestrict T (incl u)) = incl u := LinearMap.congr_fun hrT (incl u)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2]; ext i
  simp [proj, incl, zeroExtend_apply_mem _ (show (⟨i.1, hST i.2⟩ : T) ∈ {j : T | j.1 ∈ S} from i.2)]

/-- Unimodular splitting of $\Lambda : R^\iota \to M$ on all finite faces $\sigma \in F$. -/
def IsUnimodularlySplit (Λ : (ι → R) →ₗ[R] M) (F : LowerSet (Set ι)) : Prop :=
  ∀ σ : Finset ι, (σ : Set ι) ∈ F → ∃ r : M →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id

/-- Definitional unfolding of `LinearMap.IsUnimodularlySplit`. -/
lemma isUnimodularlySplit_def (Λ : (ι → R) →ₗ[R] M) (F : LowerSet (Set ι)) :
    Λ.IsUnimodularlySplit F = ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      ∃ r : M →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id := rfl

/-- Characterization of `LinearMap.IsUnimodularlySplit` via left inverses on finite faces. -/
@[grind =] theorem isUnimodularlySplit_iff {Λ : (ι → R) →ₗ[R] M} {F : LowerSet (Set ι)} :
    Λ.IsUnimodularlySplit F ↔ ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      ∃ r : M →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id := Iff.rfl

/-- Unimodular splitting is antitone in $F$. -/
theorem IsUnimodularlySplit.mono {Λ : (ι → R) →ₗ[R] M} {F₁ F₂ : LowerSet (Set ι)} (hF : F₁ ≤ F₂)
    (h : Λ.IsUnimodularlySplit F₂) : Λ.IsUnimodularlySplit F₁ := fun σ hσ ↦ h σ (hF hσ)

/-- Post-composing $\Lambda$ with $M \simeq_R M'$ preserves unimodular splitting. -/
theorem isUnimodularlySplit_comp_equiv_iff {M' : Type*} [AddCommMonoid M'] [Module R M']
    (eM : M ≃ₗ[R] M') (Λ : (ι → R) →ₗ[R] M) (F : LowerSet (Set ι)) :
    (eM.toLinearMap.comp Λ).IsUnimodularlySplit F ↔ Λ.IsUnimodularlySplit F :=
  ⟨fun h σ hσ ↦ let ⟨r', hr'⟩ := h σ hσ
    ⟨r'.comp eM.toLinearMap, LinearMap.ext fun u ↦ LinearMap.congr_fun hr' u⟩,
   fun h σ hσ ↦ let ⟨r, hr⟩ := h σ hσ; ⟨r.comp eM.symm.toLinearMap, LinearMap.ext fun u ↦ by
     change r (eM.symm (eM (Λ.faceRestrict σ u))) = u
     rw [eM.symm_apply_apply]; exact LinearMap.congr_fun hr u⟩⟩
end FaceRestrict
end LinearMap
namespace PreAbstractSimplicialComplex
variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
/-- Unimodular splitting of $\Lambda : R^\iota \to M$ on a precomplex `K`. -/
def IsUnimodularlySplit (K : PreAbstractSimplicialComplex ι) (Λ : (ι → R) →ₗ[R] M) : Prop :=
  Λ.IsUnimodularlySplit K.faceIdeal

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsUnimodularlySplit`. -/
lemma isUnimodularlySplit_def (K : PreAbstractSimplicialComplex ι) (Λ : (ι → R) →ₗ[R] M) :
    K.IsUnimodularlySplit Λ = Λ.IsUnimodularlySplit K.faceIdeal := rfl

/-- Characterization of `PreAbstractSimplicialComplex.IsUnimodularlySplit` on simplices of `K`. -/
@[grind =] theorem isUnimodularlySplit_iff {K : PreAbstractSimplicialComplex ι}
    {Λ : (ι → R) →ₗ[R] M} : K.IsUnimodularlySplit Λ ↔
      ∀ σ ∈ K, ∃ r : M →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id := by
  rw [isUnimodularlySplit_def, LinearMap.isUnimodularlySplit_iff]
  refine ⟨fun h σ hσ ↦ h σ (K.coe_mem_faceIdeal_iff.mpr (Or.inr hσ)), fun h σ hσ ↦ ?_⟩
  rcases K.coe_mem_faceIdeal_iff.mp hσ with rfl | hmem
  · exact ⟨0, LinearMap.ext fun _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
  · exact h σ hmem
end PreAbstractSimplicialComplex
namespace AbstractSimplicialComplex
variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
/-- Unimodular splitting of $\Lambda : R^\iota \to M$ on `K`. -/
def IsUnimodularlySplit (K : AbstractSimplicialComplex ι) (Λ : (ι → R) →ₗ[R] M) : Prop :=
  Λ.IsUnimodularlySplit K.faceIdeal

/-- Definitional unfolding of `AbstractSimplicialComplex.IsUnimodularlySplit`. -/
lemma isUnimodularlySplit_def (K : AbstractSimplicialComplex ι) (Λ : (ι → R) →ₗ[R] M) :
    K.IsUnimodularlySplit Λ = Λ.IsUnimodularlySplit K.faceIdeal := rfl

/-- Characterization of `AbstractSimplicialComplex.IsUnimodularlySplit` on simplices of `K`. -/
@[grind =] theorem isUnimodularlySplit_iff {K : AbstractSimplicialComplex ι}
    {Λ : (ι → R) →ₗ[R] M} : K.IsUnimodularlySplit Λ ↔
      ∀ σ ∈ K, ∃ r : M →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id :=
  K.toPreAbstractSimplicialComplex.isUnimodularlySplit_iff
end AbstractSimplicialComplex
namespace LinearMap
section InducedTorusHoms
variable {ι κ : Type*} [Fintype ι] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
/-- Induced additive torus homomorphism `UnitAddTorus ι →+ UnitAddTorus κ`. -/
noncomputable def addTorusHom : UnitAddTorus ι →+ UnitAddTorus κ where
  toFun θ j := ∑ i : ι, Λ (Pi.classicalSingle i 1) j • θ i
  map_zero' := by ext j; simp
  map_add' _ _ := by ext j; simp [smul_add, Finset.sum_add_distrib]

/-- Coordinate sum formula for `LinearMap.addTorusHom`. -/
@[simp, grind =] theorem addTorusHom_apply (θ : UnitAddTorus ι) (j : κ) :
    Λ.addTorusHom θ j = ∑ i : ι, Λ (Pi.classicalSingle i 1) j • θ i := rfl

/-- The identity linear map on $\mathbb{Z}^\iota$ induces `AddMonoidHom.id (UnitAddTorus ι)`. -/
@[simp] theorem addTorusHom_id :
    (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)).addTorusHom = AddMonoidHom.id (UnitAddTorus ι) := by
  classical ext θ j; simp [addTorusHom_apply, Pi.classicalSingle_eq_single, Pi.single_apply]

/-- Multiplicative torus map $\widehat{\Theta}_\Lambda$ via `TauCeti.unitAddTorusEquivPiCircle`. -/
noncomputable def circleTorusHom : (ι → Circle) →* (κ → Circle) where
  toFun t := (TauCeti.unitAddTorusEquivPiCircle
    (Λ.addTorusHom (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t)))).toMul
  map_one' := by rw [ofMul_one, map_zero, map_zero, map_zero]; rfl
  map_mul' _ _ := by rw [ofMul_mul, map_add, map_add, map_add]; rfl

/-- Definitional unfolding of `LinearMap.circleTorusHom`. -/
lemma circleTorusHom_def (t : ι → Circle) : Λ.circleTorusHom t = (TauCeti.unitAddTorusEquivPiCircle
    (Λ.addTorusHom (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t)))).toMul := rfl

/-- Monomial product formula $(\widehat{\Theta}_\Lambda(t))_j = \prod_i t_i^{\Lambda(e_i)_j}$. -/
@[simp, grind =] theorem circleTorusHom_apply (t : ι → Circle) (j : κ) :
    Λ.circleTorusHom t j = ∏ i : ι, (t i) ^ (Λ (Pi.classicalSingle i 1) j) := by
  rw [circleTorusHom_def, TauCeti.toMul_unitAddTorusEquivPiCircle_apply, addTorusHom_apply]
  refine (AddCircle.toCircle_addChar.map_sum_eq_prod Finset.univ _).trans
    (Finset.prod_congr rfl fun i _ ↦ ?_)
  change AddCircle.toCircle _ = _
  rw [AddCircle.toCircle_zsmul, ← TauCeti.toMul_unitAddTorusEquivPiCircle_apply,
    ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]

/-- The identity linear map on $\mathbb{Z}^\iota$ induces `MonoidHom.id (ι → Circle)`. -/
@[simp] theorem circleTorusHom_id :
    (LinearMap.id : (ι → ℤ) →ₗ[ℤ] (ι → ℤ)).circleTorusHom = MonoidHom.id (ι → Circle) :=
  DFunLike.ext _ _ fun t ↦ by rw [circleTorusHom_def, addTorusHom_id, AddMonoidHom.id_apply,
    ContinuousAddEquiv.apply_symm_apply, toMul_ofMul, MonoidHom.id_apply]

/-- $\ker \widehat{\Theta}_\Lambda$ corresponds to $\ker \Theta_\Lambda$ under the torus Equiv. -/
theorem mem_ker_circleTorusHom_iff (t : ι → Circle) : t ∈ Λ.circleTorusHom.ker ↔
    TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t) ∈ Λ.addTorusHom.ker := by
  rw [MonoidHom.mem_ker, AddMonoidHom.mem_ker, circleTorusHom_def]
  exact ⟨fun h ↦ TauCeti.unitAddTorusEquivPiCircle.injective
      (by rw [map_zero]; exact Additive.toMul.injective h), fun h ↦ by rw [h, map_zero]; rfl⟩
end InducedTorusHoms
/-- Functoriality of `LinearMap.addTorusHom` under composition of integer linear maps. -/
theorem addTorusHom_comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] (A : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (B : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) : (A.comp B).addTorusHom = A.addTorusHom.comp B.addTorusHom := by
  refine DFunLike.ext _ _ fun θ ↦ funext fun m ↦ ?_
  rw [addTorusHom_apply, AddMonoidHom.comp_apply, addTorusHom_apply]
  have hB : ∀ i : ι, (A.comp B) (Pi.classicalSingle i 1) m =
      ∑ k : κ, B (Pi.classicalSingle i 1) k * A (Pi.classicalSingle k 1) m := fun i ↦ by
    rw [LinearMap.comp_apply]
    conv_lhs => rw [Pi.eq_sum_classicalSingle (B (Pi.classicalSingle i 1)), map_sum]
    simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change A (B (Pi.classicalSingle i 1) k • Pi.classicalSingle k 1) m = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hB, Finset.sum_smul, addTorusHom_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, mul_smul]

/-- Functoriality of `LinearMap.circleTorusHom` under composition of integer linear maps. -/
theorem circleTorusHom_comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] (A : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (B : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    (A.comp B).circleTorusHom = A.circleTorusHom.comp B.circleTorusHom :=
  DFunLike.ext _ _ fun _ ↦ by rw [circleTorusHom_def, addTorusHom_comp, AddMonoidHom.comp_apply,
    MonoidHom.comp_apply, circleTorusHom_def, circleTorusHom_def, ofMul_toMul,
    ContinuousAddEquiv.symm_apply_apply]

private lemma mem_piCoord_circle_iff {ι : Type*} (S : Set ι) (t : ι → Circle) :
    t ∈ Subgroup.piCoord (fun _ : ι ↦ Circle) S ↔
      TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t) ∈
        AddSubgroup.piCoord (fun _ : ι ↦ UnitAddCircle) S := by
  rw [Subgroup.mem_piCoord_iff, AddSubgroup.mem_piCoord_iff]
  refine ⟨fun h i hi ↦ by rw [TauCeti.unitAddTorusEquivPiCircle_symm_apply, h i hi,
      AddCircle.homeomorphCircle_symm_one one_ne_zero], fun h i hi ↦ ?_⟩
  have hmul : (TauCeti.unitAddTorusEquivPiCircle
      (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t))).toMul i = 1 := by
    rw [TauCeti.toMul_unitAddTorusEquivPiCircle_apply, h i hi, AddCircle.toCircle_zero]
  simpa using hmul

/-- Coordinate-kernel triviality for `circleTorusHom` matches that of `addTorusHom`. -/
theorem ker_circleTorusHom_inf_piCoord_eq_bot_iff {ι κ : Type*} [Fintype ι]
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) :
    Λ.circleTorusHom.ker ⊓ Subgroup.piCoord (fun _ : ι ↦ Circle) S = ⊥ ↔
      Λ.addTorusHom.ker ⊓ AddSubgroup.piCoord (fun _ : ι ↦ UnitAddCircle) S = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall, AddSubgroup.eq_bot_iff_forall]
  refine ⟨fun h θ hθ ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hker, hcoord⟩ := AddSubgroup.mem_inf.mp hθ
    let t := (TauCeti.unitAddTorusEquivPiCircle θ).toMul
    have ht_symm : TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul t) = θ := by simp [t]
    rw [← ht_symm, h t (Subgroup.mem_inf.mpr
      ⟨(mem_ker_circleTorusHom_iff Λ t).mpr (ht_symm.symm ▸ hker),
        (mem_piCoord_circle_iff S t).mpr (ht_symm.symm ▸ hcoord)⟩), ofMul_one, map_zero]
  · obtain ⟨hker, hcoord⟩ := Subgroup.mem_inf.mp ht
    simpa using congrArg (fun x ↦ (TauCeti.unitAddTorusEquivPiCircle x).toMul) (h _
      (AddSubgroup.mem_inf.mpr
        ⟨(mem_ker_circleTorusHom_iff Λ t).mp hker, (mem_piCoord_circle_iff S t).mp hcoord⟩))
section IntUnitsHom
variable {ι κ : Type*} (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
/-- Sign-group homomorphism $\widetilde{\Theta}_\Lambda$ via `zmod2MulEquivIntUnits`. -/
def intUnitsHom : (ι → ℤˣ) →* (κ → ℤˣ) where
  toFun ε j := zmod2MulEquivIntUnits
    (Multiplicative.ofAdd (Λ (fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd) j))
  map_one' := funext fun _ ↦ by
    have h0 : (fun i : ι ↦ (zmod2MulEquivIntUnits.symm ((1 : ι → ℤˣ) i)).toAdd) = 0 := by ext; rfl
    rw [h0, map_zero]; rfl
  map_mul' δ ε := funext fun j ↦ by
    have hadd : (fun i : ι ↦ (zmod2MulEquivIntUnits.symm ((δ * ε) i)).toAdd) =
        (fun i ↦ (zmod2MulEquivIntUnits.symm (δ i)).toAdd) +
          (fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd) := by
      ext i; simp [Pi.mul_apply, map_mul, toAdd_mul]
    rw [Pi.mul_apply, hadd, map_add, Pi.add_apply, ofAdd_add, map_mul]

/-- Coordinate evaluation formula for `LinearMap.intUnitsHom`. -/
@[simp, grind =] theorem intUnitsHom_apply (ε : ι → ℤˣ) (j : κ) : Λ.intUnitsHom ε j =
    zmod2MulEquivIntUnits
      (Multiplicative.ofAdd (Λ (fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd) j)) := rfl

/-- The identity mod-$2$ linear map induces `MonoidHom.id (ι → ℤˣ)`. -/
@[simp] theorem intUnitsHom_id :
    (LinearMap.id : (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2)).intUnitsHom = MonoidHom.id (ι → ℤˣ) :=
  DFunLike.ext _ _ fun ε ↦ funext fun j ↦ by rw [intUnitsHom_apply, LinearMap.id_apply,
    ofAdd_toAdd, MulEquiv.apply_symm_apply, MonoidHom.id_apply]

/-- $\varepsilon \in \ker \widetilde{\Theta}_\Lambda$ iff its mod-$2$ preimage lies in `ker Λ`. -/
theorem mem_ker_intUnitsHom_iff (ε : ι → ℤˣ) : ε ∈ Λ.intUnitsHom.ker ↔
    (fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd) ∈ LinearMap.ker Λ := by
  rw [MonoidHom.mem_ker, LinearMap.mem_ker, funext_iff, funext_iff]; exact forall_congr' fun j ↦ by
    rw [intUnitsHom_apply, Pi.one_apply, Pi.zero_apply, ← zmod2MulEquivIntUnits_one,
      zmod2MulEquivIntUnits.injective.eq_iff, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]

/-- Coordinate-kernel triviality for `intUnitsHom` matches that of `Λ` over `ZMod 2`. -/
theorem ker_intUnitsHom_inf_piCoord_eq_bot_iff (S : Set ι) :
    Λ.intUnitsHom.ker ⊓ Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S = ⊥ ↔
      Λ.toAddMonoidHom.ker ⊓ AddSubgroup.piCoord (fun _ : ι ↦ ZMod 2) S = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall, AddSubgroup.eq_bot_iff_forall]
  refine ⟨fun h u hu ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨hker, hcoord⟩ := AddSubgroup.mem_inf.mp hu
    let ε : ι → ℤˣ := fun i ↦ zmod2MulEquivIntUnits (Multiplicative.ofAdd (u i))
    have hε_u : (fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd) = u := by ext i; simp [ε]
    have hε_coord : ε ∈ Subgroup.piCoord (fun _ : ι ↦ ℤˣ) S := Subgroup.mem_piCoord_iff.mpr
      fun i hi ↦ by simp [ε, (AddSubgroup.mem_piCoord_iff.mp hcoord) i hi]
    rw [← hε_u, h ε (Subgroup.mem_inf.mpr
      ⟨(mem_ker_intUnitsHom_iff Λ ε).mpr (hε_u.symm ▸ hker), hε_coord⟩)]; ext i; simp
  · obtain ⟨hker, hcoord⟩ := Subgroup.mem_inf.mp hε
    have hu_coord : (fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd) ∈
        AddSubgroup.piCoord (fun _ : ι ↦ ZMod 2) S := AddSubgroup.mem_piCoord_iff.mpr fun i hi ↦ by
      simp [(Subgroup.mem_piCoord_iff.mp hcoord) i hi]
    have hu0 := h _ (AddSubgroup.mem_inf.mpr ⟨(mem_ker_intUnitsHom_iff Λ ε).mp hker, hu_coord⟩)
    ext i; simpa using congrArg zmod2MulEquivIntUnits (toAdd_eq_zero.mp (congrFun hu0 i))
end IntUnitsHom
private lemma zmod2MulEquivIntUnits_smul_eq_pow (c : ZMod 2) (u : ℤˣ) :
    zmod2MulEquivIntUnits (Multiplicative.ofAdd (c * (zmod2MulEquivIntUnits.symm u).toAdd)) =
      u ^ c.val := by rcases Int.units_eq_one_or u with rfl | rfl <;> fin_cases c <;> decide

/-- Monomial product formula for `LinearMap.intUnitsHom` over a finite index type. -/
theorem intUnitsHom_apply_prod {ι κ : Type*} [Fintype ι] (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2))
    (ε : ι → ℤˣ) (j : κ) :
    Λ.intUnitsHom ε j = ∏ i : ι, (ε i) ^ (Λ (Pi.classicalSingle i 1) j).val := by
  rw [intUnitsHom_apply]; let u : ι → ZMod 2 := fun i ↦ (zmod2MulEquivIntUnits.symm (ε i)).toAdd
  have hu : Λ u j = ∑ i : ι, Λ (Pi.classicalSingle i 1) j * u i := by
    conv_lhs => rw [Pi.eq_sum_classicalSingle u, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hu, ofAdd_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ zmod2MulEquivIntUnits_smul_eq_pow _ (ε i)

/-- Functoriality of `LinearMap.intUnitsHom` under composition of mod-$2$ linear maps. -/
theorem intUnitsHom_comp {ι κ μ : Type*} (A : (κ → ZMod 2) →ₗ[ZMod 2] (μ → ZMod 2))
    (B : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) :
    (A.comp B).intUnitsHom = A.intUnitsHom.comp B.intUnitsHom :=
  DFunLike.ext _ _ fun _ ↦ funext fun _ ↦ by simp only [intUnitsHom_apply, MonoidHom.comp_apply,
    LinearMap.comp_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- *Strong-rank-condition face bound*: $|\sigma| \le |\kappa|$ for all finite $\sigma \in F$. -/
theorem IsUnimodularlySplit.card_le {ι κ R : Type*} [Semiring R] [StrongRankCondition R]
    [Fintype κ] {Λ : (ι → R) →ₗ[R] (κ → R)} {F : LowerSet (Set ι)} (hΛ : Λ.IsUnimodularlySplit F)
    (σ : Finset ι) (hσ : (σ : Set ι) ∈ F) : σ.card ≤ Fintype.card κ := by
  obtain ⟨r, hr⟩ := hΛ σ hσ; simpa [Fintype.card_coe] using card_le_of_injective R
    (Λ.faceRestrict σ) (Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun hr u)

/-- *Square minor determinant criterion* along a bijection $e : \sigma \simeq \kappa$. -/
theorem exists_leftInverse_faceRestrict_iff_isUnit_det {ι κ R : Type*} [CommRing R]
    (Λ : (ι → R) →ₗ[R] (κ → R)) (σ : Finset ι) (e : σ ≃ κ) :
    (∃ r : (κ → R) →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id) ↔
      IsUnit (LinearMap.det ((LinearEquiv.funCongrLeft R R e).toLinearMap.comp
        (Λ.faceRestrict σ))) := by
  let E := LinearEquiv.funCongrLeft R R e
  let T : (σ → R) →ₗ[R] (σ → R) := E.toLinearMap.comp (Λ.faceRestrict σ)
  change (∃ r : (κ → R) →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id) ↔ IsUnit T.det
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hcomp : (r.comp E.symm.toLinearMap).comp T = LinearMap.id := LinearMap.ext fun u ↦ by
      change r (E.symm (E (Λ.faceRestrict σ u))) = u
      rw [E.symm_apply_apply]; exact LinearMap.congr_fun hr u
    exact isUnit_iff_exists_inv'.mpr ⟨_, by rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]⟩
  · obtain ⟨u, hu_eq⟩ := (LinearMap.isUnit_iff_isUnit_det T).mpr hu
    refine ⟨(↑u⁻¹ : (σ → R) →ₗ[R] (σ → R)).comp E.toLinearMap, ?_⟩
    change (↑u⁻¹ : (σ → R) →ₗ[R] (σ → R)) * T = 1; rw [← hu_eq, Units.inv_mul]

/-- Left-invertibility of $\Lambda_\sigma$ with $e : \sigma \simeq \kappa$ implies bijectivity. -/
theorem bijective_faceRestrict_of_exists_leftInverse {ι κ R : Type*} [CommRing R]
    {Λ : (ι → R) →ₗ[R] (κ → R)} {σ : Finset ι} (e : σ ≃ κ)
    (h : ∃ r : (κ → R) →ₗ[R] (σ → R), r.comp (Λ.faceRestrict σ) = LinearMap.id) :
    Function.Bijective (Λ.faceRestrict σ) := by
  let E := LinearEquiv.funCongrLeft R R e
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (E.toLinearMap.comp (Λ.faceRestrict σ))).mpr
    ((exists_leftInverse_faceRestrict_iff_isUnit_det Λ σ e).mp h)
  have hT : Function.Bijective (E.toLinearMap.comp (Λ.faceRestrict σ)) :=
    ⟨Function.LeftInverse.injective (g := (↑u⁻¹ : (σ → R) →ₗ[R] (σ → R))) fun x ↦
        LinearMap.congr_fun (hu ▸ Units.inv_mul u) x,
     Function.RightInverse.surjective (g := (↑u⁻¹ : (σ → R) →ₗ[R] (σ → R))) fun x ↦
        LinearMap.congr_fun (hu ▸ Units.mul_inv u) x⟩
  simpa [Function.comp_def, E.symm_apply_apply] using E.symm.bijective.comp hT

/-- $\Lambda_\sigma$ is injective iff $(\Lambda(e_i))_{i \in \sigma}$ is linearly independent. -/
theorem injective_faceRestrict_iff_linearIndependent {ι R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (Λ : (ι → R) →ₗ[R] M) (σ : Finset ι) : Function.Injective (Λ.faceRestrict σ) ↔
      LinearIndependent R (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1)) := by
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  exact forall_congr' fun _ ↦ by rw [faceRestrict_apply_eq_sum, funext_iff]; rfl

/-- Over a division ring $K$, unimodular splitting matches facewise $K$-linear independence. -/
theorem isUnimodularlySplit_iff_linearIndependent {ι K M : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] (Λ : (ι → K) →ₗ[K] M) (F : LowerSet (Set ι)) :
    Λ.IsUnimodularlySplit F ↔ ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      LinearIndependent K (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1)) := by
  rw [isUnimodularlySplit_iff]; refine forall₂_congr fun σ _ ↦ ?_
  rw [← injective_faceRestrict_iff_linearIndependent, ← LinearMap.ker_eq_bot]
  exact ⟨fun ⟨r, hr⟩ ↦ LinearMap.ker_eq_bot.mpr
      (Function.LeftInverse.injective fun u ↦ LinearMap.congr_fun hr u),
    fun hker ↦ (Λ.faceRestrict σ).exists_leftInverse_of_injective hker⟩

private lemma addTorusHom_coe_real {α κ : Type*} [Fintype α] (f : (α → ℤ) →ₗ[ℤ] (κ → ℤ))
    (x : α → ℝ) (j : κ) : f.addTorusHom (fun i ↦ (x i : UnitAddCircle)) j =
      ((∑ i : α, (f (Pi.classicalSingle i 1) j : ℝ) * x i : ℝ) : UnitAddCircle) := by
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  change ∑ i : α, f (Pi.classicalSingle i 1) j • q (x i) = q _
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← map_zsmul, zsmul_eq_mul]

private lemma apply_cast_real_eq_sum {α κ : Type*} [Fintype α] (f : (α → ℤ) →ₗ[ℤ] (κ → ℤ))
    (u : α → ℤ) (j : κ) :
    (f u j : ℝ) = ∑ i : α, (f (Pi.classicalSingle i 1) j : ℝ) * (u i : ℝ) := by
  conv_lhs => rw [Pi.eq_sum_classicalSingle u, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- $\Theta_f$ is injective iff $f : \mathbb{Z}^\alpha \to \mathbb{Z}^\kappa$ has a left inverse. -/
theorem injective_addTorusHom_iff_exists_leftInverse {α κ : Type*} [Fintype α] [Finite κ]
    (f : (α → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Function.Injective f.addTorusHom ↔ ∃ r : (κ → ℤ) →ₗ[ℤ] (α → ℤ), r.comp f = LinearMap.id := by
  cases nonempty_fintype κ
  refine ⟨fun hinj ↦ ?_, fun ⟨r, hr⟩ ↦ Function.LeftInverse.injective (g := r.addTorusHom) fun θ ↦
    by have hc := congrArg (· θ) (addTorusHom_comp r f); rw [hr, addTorusHom_id] at hc
       exact hc.symm⟩
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0; let d : ℝ := 2 * |(u i₀ : ℝ)|
    let θ : UnitAddTorus α := fun i ↦ (((u i : ℝ) / d : ℝ) : UnitAddCircle)
    have hθ_map : f.addTorusHom θ = 0 := by
      ext j; rw [addTorusHom_coe_real]
      have hsum : ∑ i : α, (f (Pi.classicalSingle i 1) j : ℝ) * ((u i : ℝ) / d) = (f u j : ℝ) / d :=
        by rw [apply_cast_real_eq_sum, div_eq_mul_inv, Finset.sum_mul]
           exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, hu, Pi.zero_apply, Int.cast_zero, zero_div]; exact QuotientAddGroup.mk_zero _
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (congrFun (hinj (hθ_map.trans (map_zero _).symm)) i₀); rw [zsmul_one] at hn
    have habs : |(n : ℝ)| = 1 / 2 := by
      have hpos : (0 : ℝ) < |(u i₀ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hi₀)
      rw [hn, abs_div, abs_of_pos (by positivity : 0 < d)]; dsimp only [d]; field_simp
    have h2 : 2 * |n| = 1 := Int.cast_injective (α := ℝ) (by
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_abs, habs]; norm_num); omega
  let Q := (κ → ℤ) ⧸ LinearMap.range f; have htf : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]; intro k q hkq; by_cases hk : k = 0
    · exact Or.inl hk
    · right; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq; obtain ⟨u, hu⟩ := hkq
      have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      let θ : UnitAddTorus α := fun i ↦ (((u i : ℝ) / (k : ℝ) : ℝ) : UnitAddCircle)
      have hθ_map : f.addTorusHom θ = 0 := by
        ext j; rw [addTorusHom_coe_real]; have hfu : (f u j : ℝ) = (k : ℝ) * (y j : ℝ) := by
          have := congrFun hu j; simp only [Pi.smul_apply, smul_eq_mul] at this; exact_mod_cast this
        have hsum : ∑ i : α, (f (Pi.classicalSingle i 1) j : ℝ) * ((u i : ℝ) / (k : ℝ)) =
            (y j : ℝ) := by
          rw [← mul_div_cancel_left₀ (y j : ℝ) hkR, ← hfu, apply_cast_real_eq_sum, div_eq_mul_inv,
            Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]; exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨y j, zsmul_one (y j)⟩
      have hθ0 : θ = 0 := hinj (hθ_map.trans (map_zero _).symm)
      have hw : ∀ i : α, ∃ w : ℤ, u i = k * w := fun i ↦ by
        obtain ⟨w, hw⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun hθ0 i)
        rw [zsmul_one] at hw
        exact ⟨w, Int.cast_injective (α := ℝ) (by rw [Int.cast_mul, hw, mul_div_cancel₀ _ hkR])⟩
      choose w hw using hw; have hfw : k • f w = k • y := by
        rw [← map_smul, ← (funext hw : u = k • w), hu]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, smul_right_injective (κ → ℤ) hk hfw⟩
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ Q := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range f).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let p0 : (κ → ℤ) →ₗ[ℤ] (κ → ℤ) := LinearMap.id - s.comp (LinearMap.range f).mkQ
  let p : (κ → ℤ) →ₗ[ℤ] LinearMap.range f := p0.codRestrict (LinearMap.range f) fun y ↦ by
    have hker : p0 y ∈ LinearMap.ker (LinearMap.range f).mkQ := by
      rw [LinearMap.mem_ker]; change (LinearMap.range f).mkQ (y - s ((LinearMap.range f).mkQ y)) = 0
      rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    rwa [Submodule.ker_mkQ] at hker
  refine ⟨(LinearEquiv.ofInjective f hf_inj).symm.toLinearMap.comp p, ?_⟩; ext u i
  have hp : p (f u) = LinearEquiv.ofInjective f hf_inj u := by
    ext1; simp [p, p0, (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨u, rfl⟩]
  simp [hp]

private lemma ker_addTorusHom_inf_piCoord_iff_injective {ι κ : Type*} [Fintype ι]
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) [Fintype S] :
    Λ.addTorusHom.ker ⊓ AddSubgroup.piCoord (fun _ : ι ↦ UnitAddCircle) S = ⊥ ↔
      Function.Injective (Λ.faceRestrict S).addTorusHom := by
  classical
  have hcomp : (Λ.faceRestrict S).addTorusHom = Λ.addTorusHom.comp (zeroExtend ℤ S).addTorusHom :=
    addTorusHom_comp Λ (zeroExtend ℤ S)
  have hext_mem : ∀ (φ : UnitAddTorus S) (j : ι) (hj : j ∈ S),
      (zeroExtend ℤ S).addTorusHom φ j = φ ⟨j, hj⟩ := fun φ j hj ↦ by
    rw [addTorusHom_apply]; have hval : ∀ i : S, zeroExtend ℤ S (Pi.classicalSingle i 1) j • φ i =
        if i = ⟨j, hj⟩ then φ ⟨j, hj⟩ else 0 := fun i ↦ by
      rw [zeroExtend_classicalSingle]; by_cases hij : i = ⟨j, hj⟩
      · subst hij; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h),
          Pi.classicalSingle_eq_of_ne (fun h : j = i.1 ↦ hij (Subtype.ext h.symm)), zero_smul]
    simp_rw [hval]; simp
  have hext_notMem : ∀ (φ : UnitAddTorus S) (j : ι), j ∉ S →
      (zeroExtend ℤ S).addTorusHom φ j = 0 := fun φ j hj ↦ by
    rw [addTorusHom_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [zeroExtend_classicalSingle,
      Pi.classicalSingle_eq_of_ne (fun h : j = i.1 ↦ hj (h ▸ i.2)), zero_smul]
  rw [AddSubgroup.eq_bot_iff_forall, hcomp]; refine ⟨fun h φ₁ φ₂ hφ ↦ ?_, fun hinj θ hθ ↦ ?_⟩
  · have hker : (zeroExtend ℤ S).addTorusHom (φ₁ - φ₂) ∈ Λ.addTorusHom.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_sub]; exact sub_eq_zero.mpr hφ
    have hsub := h _ (AddSubgroup.mem_inf.mpr
      ⟨hker, AddSubgroup.mem_piCoord_iff.mpr fun j hj ↦ hext_notMem (φ₁ - φ₂) j hj⟩)
    ext ⟨j, hj⟩; have hj0 := congrFun hsub j
    rw [hext_mem (φ₁ - φ₂) j hj, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at hj0; exact hj0
  · obtain ⟨hker, hcoord⟩ := AddSubgroup.mem_inf.mp hθ
    have hθ_eq : (zeroExtend ℤ S).addTorusHom (fun i : S ↦ θ i.1) = θ := by
      ext j; by_cases hj : j ∈ S
      · exact hext_mem _ j hj
      · rw [hext_notMem _ j hj, (AddSubgroup.mem_piCoord_iff.mp hcoord) j hj]
    have hφ0 := hinj (a₁ := fun i : S ↦ θ i.1) (a₂ := 0)
      (by rw [AddMonoidHom.comp_apply, hθ_eq, AddMonoidHom.mem_ker.mp hker, map_zero])
    rw [← hθ_eq, hφ0, map_zero]

/-- *Integral torus splitting criterion* on $\sigma : \mathrm{Finset}\,\iota$. -/
theorem ker_addTorusHom_inf_piCoord_finset_eq_bot_iff {ι κ : Type*} [Fintype ι] [Finite κ]
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (σ : Finset ι) :
    Λ.addTorusHom.ker ⊓ AddSubgroup.piCoord (fun _ : ι ↦ UnitAddCircle) (σ : Set ι) = ⊥ ↔
      ∃ r : (κ → ℤ) →ₗ[ℤ] (σ → ℤ), r.comp (Λ.faceRestrict σ) = LinearMap.id :=
  (ker_addTorusHom_inf_piCoord_iff_injective Λ (σ : Set ι)).trans
    (injective_addTorusHom_iff_exists_leftInverse (Λ.faceRestrict σ))

/-- *Integral torus splitting criterion* on $S \subseteq \iota$. -/
theorem ker_addTorusHom_inf_piCoord_eq_bot_iff {ι κ : Type*} [Fintype ι] [Finite κ]
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (S : Set ι) :
    Λ.addTorusHom.ker ⊓ AddSubgroup.piCoord (fun _ : ι ↦ UnitAddCircle) S = ⊥ ↔
      ∃ r : (κ → ℤ) →ₗ[ℤ] (S → ℤ), r.comp (Λ.faceRestrict S) = LinearMap.id := by
  classical let _ : Fintype S := Fintype.ofFinite S
  exact (ker_addTorusHom_inf_piCoord_iff_injective Λ S).trans
    (injective_addTorusHom_iff_exists_leftInverse (Λ.faceRestrict S))

/-- `circleTorusHom Λ` is coordinate-nonsingular on $F$ iff $\Lambda$ is unimodularly split. -/
theorem isCoordNonsingular_circleTorusHom_iff_isUnimodularlySplit {ι κ : Type*} [Fintype ι]
    [Finite κ] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (F : LowerSet (Set ι)) :
    Λ.circleTorusHom.IsCoordNonsingular F ↔ Λ.IsUnimodularlySplit F := by
  rw [MonoidHom.isCoordNonsingular_iff, isUnimodularlySplit_iff]
  refine ⟨fun h σ hσ ↦ (ker_addTorusHom_inf_piCoord_finset_eq_bot_iff Λ σ).mp
      ((ker_circleTorusHom_inf_piCoord_eq_bot_iff Λ σ).mp (h σ hσ)), fun h S hS ↦ ?_⟩
  cases nonempty_fintype S; have hfin : (S.toFinset : Set ι) = S := Set.coe_toFinset S
  rw [ker_circleTorusHom_inf_piCoord_eq_bot_iff, ← hfin,
    ker_addTorusHom_inf_piCoord_finset_eq_bot_iff]; exact h S.toFinset (hfin.symm ▸ hS)

/-- `intUnitsHom Λ` is coordinate-nonsingular on $F$ iff facewise mod-$2$ linearly independent. -/
theorem isCoordNonsingular_intUnitsHom_iff_linearIndependent {ι κ : Type*} [Finite ι]
    (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (F : LowerSet (Set ι)) :
    Λ.intUnitsHom.IsCoordNonsingular F ↔ ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      LinearIndependent (ZMod 2) (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1)) := by
  rw [MonoidHom.isCoordNonsingular_iff]; have hker_iff : ∀ σ : Finset ι,
      Λ.toAddMonoidHom.ker ⊓ AddSubgroup.piCoord (fun _ : ι ↦ ZMod 2) (σ : Set ι) = ⊥ ↔
        Function.Injective (Λ.faceRestrict σ) := fun σ ↦ by
    rw [AddSubgroup.eq_bot_iff_forall, injective_iff_map_eq_zero]
    refine ⟨fun h u hu ↦ ?_, fun hinj v hv ↦ ?_⟩
    · have hv0 := h _ (AddSubgroup.mem_inf.mpr
        ⟨hu, AddSubgroup.mem_piCoord_iff.mpr fun i hi ↦ zeroExtend_apply_notMem u hi⟩)
      ext ⟨i, hi⟩; have hi0 := congrFun hv0 i; rwa [zeroExtend_apply_mem u hi, Pi.zero_apply] at hi0
    · obtain ⟨hker, hcoord⟩ := AddSubgroup.mem_inf.mp hv
      have hv_eq : zeroExtend (ZMod 2) (σ : Set ι) (fun i : σ ↦ v i.1) = v := by
        ext i; by_cases hi : i ∈ (σ : Set ι)
        · exact zeroExtend_apply_mem _ hi
        · rw [zeroExtend_apply_notMem _ hi, (AddSubgroup.mem_piCoord_iff.mp hcoord) i hi]
      have hfu : Λ.faceRestrict σ (fun i : σ ↦ v i.1) = 0 := by
        rw [faceRestrict_apply, hv_eq]; exact hker
      rw [← hv_eq, hinj _ hfu, map_zero]
  refine ⟨fun h σ hσ ↦ (injective_faceRestrict_iff_linearIndependent Λ σ).mp ((hker_iff σ).mp
      ((ker_intUnitsHom_inf_piCoord_eq_bot_iff Λ σ).mp (h σ hσ))), fun h S hS ↦ ?_⟩
  cases nonempty_fintype S; have hfin : (S.toFinset : Set ι) = S := Set.coe_toFinset S
  rw [ker_intUnitsHom_inf_piCoord_eq_bot_iff, ← hfin, hker_iff,
    injective_faceRestrict_iff_linearIndependent]; exact h S.toFinset (hfin.symm ▸ hS)
end LinearMap
namespace TopologicalSpace
section IsotropyFreeness
variable {ι : Type*} {F : LowerSet (Set ι)} {H : Type*} [Group H]
private theorem forall_smul_eq_self_iff_isCoordNonsingular {G : ι → Type*} [∀ i, Group (G i)]
    {X : Type*} [MulAction (∀ i, G i) X] (Θ : (∀ i, G i) →* H)
    (hface : ∀ S ∈ F, ∃ x : X, MulAction.stabilizer (∀ i, G i) x = Subgroup.piCoord G S)
    (hstab : ∀ x : X, ∃ S ∈ F, MulAction.stabilizer (∀ i, G i) x = Subgroup.piCoord G S) :
    (∀ (k : Θ.ker) (x : X), k • x = x → k = 1) ↔ Θ.IsCoordNonsingular F := by
  rw [MonoidHom.isCoordNonsingular_iff]
  refine ⟨fun hfree S hS ↦ Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg ↦ ?_, fun hns k x hkx ↦ ?_⟩
  · obtain ⟨hg_ker, hg_coord⟩ := Subgroup.mem_inf.mp hg; obtain ⟨x, hx⟩ := hface S hS
    rw [← hx, MulAction.mem_stabilizer_iff] at hg_coord
    exact congrArg Subtype.val (hfree ⟨g, hg_ker⟩ x hg_coord)
  · obtain ⟨S, hS, hx⟩ := hstab x
    exact Subtype.ext <| (Subgroup.eq_bot_iff_forall _).mp (hns S hS) k.1
      (Subgroup.mem_inf.mpr ⟨k.2, hx ▸ (hkx : (k : ∀ i, G i) ∈ _)⟩)

/-- *Complex isotropy--freeness*: $\ker \Theta$ acts freely on $\mathcal{Z}_F$ iff nonsingular. -/
theorem forall_smul_eq_self_momentAngleComplex_iff_isCoordNonsingular (Θ : (ι → Circle) →* H) :
    (∀ (k : Θ.ker) (z : momentAngleComplex F), k • z = z → k = 1) ↔ Θ.IsCoordNonsingular F :=
  forall_smul_eq_self_iff_isCoordNonsingular Θ
    (fun S hS ↦ ⟨momentAngleFacePoint F S hS, stabilizer_momentAngleFacePoint F S hS⟩)
    (fun z ↦ ⟨complexZeroSupport z.1, complexZeroSupport_mem z, stabilizer_momentAngleComplex z⟩)

/-- `IsCancelSMul` freeness of $\ker \Theta$ on $\mathcal{Z}_F$ iff `Θ.IsCoordNonsingular F`. -/
theorem isCancelSMul_ker_momentAngleComplex_iff_isCoordNonsingular (Θ : (ι → Circle) →* H) :
    IsCancelSMul Θ.ker (momentAngleComplex F) ↔ Θ.IsCoordNonsingular F :=
  isCancelSMul_iff_eq_one_of_smul_eq.trans
    (forall_smul_eq_self_momentAngleComplex_iff_isCoordNonsingular Θ)

/-- *Real isotropy--freeness*: $\ker \Theta$ acts freely on $\mathbb{R}\mathcal{Z}_F$ iff
coordinate-nonsingular. -/
theorem forall_smul_eq_self_realMomentAngleComplex_iff_isCoordNonsingular (Θ : (ι → ℤˣ) →* H) :
    (∀ (k : Θ.ker) (x : realMomentAngleComplex F), k • x = x → k = 1) ↔ Θ.IsCoordNonsingular F :=
  forall_smul_eq_self_iff_isCoordNonsingular Θ
    (fun S hS ↦ ⟨realMomentAngleFacePoint F S hS, stabilizer_realMomentAngleFacePoint F S hS⟩)
    (fun x ↦ ⟨realZeroSupport x.1, realZeroSupport_mem x, stabilizer_realMomentAngleComplex x⟩)

/-- `IsCancelSMul` freeness on $\mathbb{R}\mathcal{Z}_F$ iff `Θ.IsCoordNonsingular F`. -/
theorem isCancelSMul_ker_realMomentAngleComplex_iff_isCoordNonsingular (Θ : (ι → ℤˣ) →* H) :
    IsCancelSMul Θ.ker (realMomentAngleComplex F) ↔ Θ.IsCoordNonsingular F :=
  isCancelSMul_iff_eq_one_of_smul_eq.trans
    (forall_smul_eq_self_realMomentAngleComplex_iff_isCoordNonsingular Θ)
end IsotropyFreeness
section FinTorusFreeness
/-- *Davis--Januszkiewicz complex freeness*: $\ker \widehat{\Theta}_\Lambda$ acts freely on
$\mathcal{Z}_F$ iff `Λ.IsUnimodularlySplit F`. -/
theorem forall_smul_eq_self_momentAngleComplex_circleTorusHom_iff {ι κ : Type*} [Fintype ι]
    [Finite κ] (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (F : LowerSet (Set ι)) :
    (∀ (k : Λ.circleTorusHom.ker) (z : momentAngleComplex F), k • z = z → k = 1) ↔
      Λ.IsUnimodularlySplit F :=
  (forall_smul_eq_self_momentAngleComplex_iff_isCoordNonsingular Λ.circleTorusHom).trans
    (Λ.isCoordNonsingular_circleTorusHom_iff_isUnimodularlySplit F)

/-- `IsCancelSMul` form of the complex Davis--Januszkiewicz freeness theorem. -/
theorem isCancelSMul_ker_circleTorusHom_momentAngleComplex_iff {ι κ : Type*} [Fintype ι] [Finite κ]
    (Λ : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (F : LowerSet (Set ι)) :
    IsCancelSMul Λ.circleTorusHom.ker (momentAngleComplex F) ↔ Λ.IsUnimodularlySplit F :=
  (isCancelSMul_ker_momentAngleComplex_iff_isCoordNonsingular Λ.circleTorusHom).trans
    (Λ.isCoordNonsingular_circleTorusHom_iff_isUnimodularlySplit F)
variable {ι κ : Type*} [Finite ι]
/-- *Mod-$2$ real freeness*: $\ker \widetilde{\Theta}_\Lambda$ acts freely on
$\mathbb{R}\mathcal{Z}_F$ iff facewise mod-$2$ linearly independent. -/
theorem forall_smul_eq_self_realMomentAngleComplex_intUnitsHom_iff_linearIndependent
    (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (F : LowerSet (Set ι)) :
    (∀ (k : Λ.intUnitsHom.ker) (x : realMomentAngleComplex F), k • x = x → k = 1) ↔
      ∀ σ : Finset ι, (σ : Set ι) ∈ F →
        LinearIndependent (ZMod 2) (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1)) :=
  (forall_smul_eq_self_realMomentAngleComplex_iff_isCoordNonsingular Λ.intUnitsHom).trans
    (Λ.isCoordNonsingular_intUnitsHom_iff_linearIndependent F)

/-- `IsCancelSMul` form of mod-$2$ real moment-angle freeness via linear independence. -/
theorem isCancelSMul_ker_intUnitsHom_realMomentAngleComplex_iff_linearIndependent
    (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (F : LowerSet (Set ι)) :
    IsCancelSMul Λ.intUnitsHom.ker (realMomentAngleComplex F) ↔ ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      LinearIndependent (ZMod 2) (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1)) :=
  (isCancelSMul_ker_realMomentAngleComplex_iff_isCoordNonsingular Λ.intUnitsHom).trans
    (Λ.isCoordNonsingular_intUnitsHom_iff_linearIndependent F)

/-- `IsCancelSMul` form of mod-$2$ real moment-angle freeness via unimodular splitting. -/
theorem isCancelSMul_ker_intUnitsHom_realMomentAngleComplex_iff_isUnimodularlySplit
    (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (F : LowerSet (Set ι)) :
    IsCancelSMul Λ.intUnitsHom.ker (realMomentAngleComplex F) ↔ Λ.IsUnimodularlySplit F :=
  (isCancelSMul_ker_intUnitsHom_realMomentAngleComplex_iff_linearIndependent Λ F).trans
    (Λ.isUnimodularlySplit_iff_linearIndependent F).symm
end FinTorusFreeness
section SmallCover
variable {ι κ : Type*} (Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)) (F : LowerSet (Set ι))
/-- Small-cover orbit quotient $\mathbb{R}\mathcal{Z}_F / \ker \widetilde{\Theta}_\Lambda$. -/
def smallCover : Type _ := MulAction.orbitRel.Quotient Λ.intUnitsHom.ker (realMomentAngleComplex F)

/-- Definitional unfolding of `TopologicalSpace.smallCover`. -/
lemma smallCover_def :
    smallCover Λ F = MulAction.orbitRel.Quotient Λ.intUnitsHom.ker (realMomentAngleComplex F) := rfl

/-- Quotient topology on `TopologicalSpace.smallCover Λ F`. -/
instance instTopologicalSpaceSmallCover : TopologicalSpace (smallCover Λ F) := inferInstanceAs
  (TopologicalSpace (MulAction.orbitRel.Quotient Λ.intUnitsHom.ker (realMomentAngleComplex F)))

/-- Orbit projection $\pi_\Lambda : \mathbb{R}\mathcal{Z}_F \to \mathrm{smallCover}\,\Lambda\,F$. -/
noncomputable def smallCoverProj : realMomentAngleComplex F → smallCover Λ F :=
  Quotient.mk (MulAction.orbitRel Λ.intUnitsHom.ker (realMomentAngleComplex F))

/-- Definitional unfolding of `TopologicalSpace.smallCoverProj`. -/
lemma smallCoverProj_def : smallCoverProj Λ F =
    Quotient.mk (MulAction.orbitRel Λ.intUnitsHom.ker (realMomentAngleComplex F)) := rfl

/-- `TopologicalSpace.smallCoverProj Λ F` is invariant under `Λ.intUnitsHom.ker`. -/
@[simp, grind =] lemma smallCoverProj_smul (k : Λ.intUnitsHom.ker) (x : realMomentAngleComplex F) :
    smallCoverProj Λ F (k • x) = smallCoverProj Λ F x := Quotient.sound ⟨k, rfl⟩

/-- Fibers of `TopologicalSpace.smallCoverProj Λ F` are `Λ.intUnitsHom.ker`-orbits. -/
lemma smallCoverProj_eq_iff {x y : realMomentAngleComplex F} :
    smallCoverProj Λ F x = smallCoverProj Λ F y ↔ x ∈ MulAction.orbit Λ.intUnitsHom.ker y :=
  Quotient.eq''

/-- Over finite $\iota$, `TopologicalSpace.smallCover Λ F` is compact. -/
instance instCompactSpaceSmallCover [Finite ι] : CompactSpace (smallCover Λ F) := by
  have := isCompact_iff_compactSpace.mp (isCompact_realMomentAngleComplex F); exact inferInstanceAs
    (CompactSpace (MulAction.orbitRel.Quotient Λ.intUnitsHom.ker (realMomentAngleComplex F)))

/-- Over finite $\iota$, `TopologicalSpace.smallCover Λ F` is Hausdorff (`T2Space`). -/
instance instT2SpaceSmallCover [Finite ι] : T2Space (smallCover Λ F) := by
  have := isCompact_iff_compactSpace.mp (isCompact_realMomentAngleComplex F)
  have : ContinuousConstSMul Λ.intUnitsHom.ker (realMomentAngleComplex F) :=
    TauCeti.Subgroup.continuousConstSMul Λ.intUnitsHom.ker
  exact inferInstanceAs
    (T2Space (MulAction.orbitRel.Quotient Λ.intUnitsHom.ker (realMomentAngleComplex F)))
end SmallCover
/-- *Small-cover quotient covering theorem* under mod-$2$ facewise linear independence. -/
theorem isQuotientCoveringMap_smallCoverProj {ι κ : Type*} [Finite ι]
    {Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {F : LowerSet (Set ι)}
    (hΛ : ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      LinearIndependent (ZMod 2) (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1))) :
    IsQuotientCoveringMap (smallCoverProj Λ F) Λ.intUnitsHom.ker := by
  have := isCompact_iff_compactSpace.mp (isCompact_realMomentAngleComplex F)
  have : ContinuousConstSMul Λ.intUnitsHom.ker (realMomentAngleComplex F) :=
    TauCeti.Subgroup.continuousConstSMul Λ.intUnitsHom.ker
  have := (isCancelSMul_ker_intUnitsHom_realMomentAngleComplex_iff_linearIndependent Λ F).mpr hΛ
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- `smallCoverProj Λ F` is a covering map under mod-$2$ facewise linear independence. -/
theorem isCoveringMap_smallCoverProj {ι κ : Type*} [Finite ι]
    {Λ : (ι → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2)} {F : LowerSet (Set ι)}
    (hΛ : ∀ σ : Finset ι, (σ : Set ι) ∈ F →
      LinearIndependent (ZMod 2) (fun i : σ ↦ Λ (Pi.classicalSingle i.1 1))) :
    IsCoveringMap (smallCoverProj Λ F) := (isQuotientCoveringMap_smallCoverProj hΛ).isCoveringMap
end TopologicalSpace
end
public section
namespace TopologicalSpace
section FinThreeWitnesses
private lemma exists_notMem_bd2 {σ : Finset (Fin 3)}
    (hσ : (σ : Set (Fin 3)) ∈ (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal) :
    ∃ k : Fin 3, k ∉ σ := by
  rw [AbstractSimplicialComplex.faceIdeal_simplexBoundaryUniv,
    PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff] at hσ
  by_contra h_all; push Not at h_all; exact hσ (Set.eq_univ_of_forall fun k ↦ h_all k)

private lemma pair_zero_one_mem_bd2 :
    ({0, 1} : Set (Fin 3)) ∈ (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal := by
  rw [AbstractSimplicialComplex.faceIdeal_simplexBoundaryUniv,
    PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff]
  intro hu; have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hu.symm ▸ Set.mem_univ 2; simp at h2

private def fin3RowMap {R : Type*} [CommRing R] (a c : R) : (Fin 3 → R) →ₗ[R] (Fin 2 → R) where
  toFun u j := if j = 0 then a * u 0 + c * u 2 else u 1 + c * u 2
  map_add' _ _ := by ext j; fin_cases j <;> dsimp only [Pi.add_apply] <;> split_ifs <;> ring
  map_smul' _ _ := by
    ext j; fin_cases j <;> dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      split_ifs <;> ring

private def stdRetr {R : Type*} [CommRing R] (ε : R) (k : Fin 3) (σ : Finset (Fin 3)) :
    (Fin 2 → R) →ₗ[R] (σ → R) where
  toFun v i := if k = 0 then (if i.1 = 1 then v 1 - v 0 else ε * v 0)
    else if k = 1 then (if i.1 = 0 then v 0 - v 1 else ε * v 1) else (if i.1 = 0 then v 0 else v 1)
  map_add' _ _ := by ext i; fin_cases k <;> dsimp <;> split_ifs <;> ring
  map_smul' _ _ := by ext i; fin_cases k <;> dsimp <;> split_ifs <;> ring

private lemma stdSplitOfRing {R : Type*} [CommRing R] (ε : R) (hε : ε * ε = 1) :
    (fin3RowMap 1 ε).IsUnimodularlySplit
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal := by
  rw [LinearMap.isUnimodularlySplit_iff]; intro σ hσ; obtain ⟨k, hk⟩ := exists_notMem_bd2 hσ
  refine ⟨stdRetr ε k σ, LinearMap.ext fun u ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
  fin_cases k <;> fin_cases i <;> first | exact False.elim (hk hi) |
    (dsimp [stdRetr, fin3RowMap, LinearMap.faceRestrict] at hk hi ⊢
     rw [LinearMap.zeroExtend_apply_notMem u hk, LinearMap.zeroExtend_apply_mem u hi]
     first | linear_combination | linear_combination u ⟨2, hi⟩ * hε)

/-- Standard $\mathbb{C}P^2$ map sending $e_0, e_1, e_2$ to $(1, 0), (0, 1), (-1, -1)$. -/
def cp2StdCharMap : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := fin3RowMap 1 (-1)

/-- Coordinate evaluation formula for `cp2StdCharMap`. -/
@[simp, grind =] lemma cp2StdCharMap_apply (u : Fin 3 → ℤ) (j : Fin 2) :
    cp2StdCharMap u j = if j = 0 then u 0 - u 2 else u 1 - u 2 := by
  dsimp [cp2StdCharMap, fin3RowMap]; split_ifs <;> ring

/-- `cp2StdCharMap` is unimodularly split on $\partial \Delta^2$. -/
theorem isUnimodularlySplit_cp2StdCharMap : cp2StdCharMap.IsUnimodularlySplit
    (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  stdSplitOfRing (-1 : ℤ) (by ring)

/-- Kernel of `cp2StdCharMap.circleTorusHom` acts freely on $\mathcal{Z}_{\partial\Delta^2}$. -/
theorem isCancelSMul_ker_cp2StdCharMap_momentAngleComplex :
    IsCancelSMul cp2StdCharMap.circleTorusHom.ker
      (momentAngleComplex (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal) :=
  (isCancelSMul_ker_circleTorusHom_momentAngleComplex_iff cp2StdCharMap _).mpr
    isUnimodularlySplit_cp2StdCharMap

/-- Positive witness for `LinearMap.IsUnimodularlySplit` on `Fin 3` over $\mathbb{Z}$. -/
theorem exists_isUnimodularlySplit_fin_three : ∃ Λ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ),
    Λ.IsUnimodularlySplit (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  ⟨cp2StdCharMap, isUnimodularlySplit_cp2StdCharMap⟩

/-- Positive witness for `MonoidHom.IsCoordNonsingular` on `(Fin 3 → Circle)`. -/
theorem exists_isCoordNonsingular_circle_fin_three : ∃ Θ : (Fin 3 → Circle) →* (Fin 2 → Circle),
    Θ.IsCoordNonsingular (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  ⟨cp2StdCharMap.circleTorusHom,
    (cp2StdCharMap.isCoordNonsingular_circleTorusHom_iff_isUnimodularlySplit _).mpr
      isUnimodularlySplit_cp2StdCharMap⟩

/-- Weighted $(2, 1, 1)$ map $e_0 \mapsto (2, 0)$, $e_1 \mapsto (0, 1)$, $e_2 \mapsto (-1, -1)$. -/
def weightedCp2CharMap : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := fin3RowMap 2 (-1)

/-- Coordinate evaluation formula for `weightedCp2CharMap`. -/
@[simp, grind =] lemma weightedCp2CharMap_apply (u : Fin 3 → ℤ) (j : Fin 2) :
    weightedCp2CharMap u j = if j = 0 then 2 * u 0 - u 2 else u 1 - u 2 := by
  dsimp [weightedCp2CharMap, fin3RowMap]; split_ifs <;> ring

/-- Over $\mathbb{Q}$, columns of `weightedCp2CharMap` on $\sigma \in \partial\Delta^2$ are
linearly independent. -/
theorem linearIndependent_rat_weightedCp2CharMap (σ : Finset (Fin 3))
    (hσ : (σ : Set (Fin 3)) ∈ (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal) :
    LinearIndependent ℚ
      (fun (i : σ) (j : Fin 2) ↦ (weightedCp2CharMap (Pi.classicalSingle i.1 1) j : ℚ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; obtain ⟨k, hk⟩ := exists_notMem_bd2 hσ
  let u : Fin 3 → ℚ := LinearMap.zeroExtend ℚ (σ : Set (Fin 3)) c
  have hu_col (j : Fin 2) : (fin3RowMap 2 (-1 : ℚ)) u j = 0 := by
    have hj := congrFun hc j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hj
    change (fin3RowMap 2 (-1 : ℚ)).faceRestrict σ c j = 0
    rw [LinearMap.faceRestrict_apply_eq_sum, Finset.sum_apply, ← hj]
    exact Finset.sum_congr rfl fun ⟨m, _⟩ _ ↦ by
      fin_cases m <;> fin_cases j <;> simp [fin3RowMap, Pi.classicalSingle_eq_single]
  have h0 := hu_col 0; have h1 := hu_col 1; dsimp [fin3RowMap] at h0 h1
  have hk0 : u k = 0 := LinearMap.zeroExtend_apply_notMem c hk
  intro ⟨i, hi⟩; rw [← LinearMap.zeroExtend_apply_mem c hi]; change u i = 0
  fin_cases k <;> fin_cases i <;> dsimp at hk0 ⊢ <;> linarith

/-- `weightedCp2CharMap` is not unimodularly split over $\mathbb{Z}$ on $\partial \Delta^2$. -/
theorem not_isUnimodularlySplit_weightedCp2CharMap : ¬ weightedCp2CharMap.IsUnimodularlySplit
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal := by
  rw [LinearMap.isUnimodularlySplit_iff]; intro h; let σ : Finset (Fin 3) := {0, 1}
  obtain ⟨r, hr⟩ := h σ (by simpa [σ] using pair_zero_one_mem_bd2)
  let i0 : σ := ⟨0, by simp [σ]⟩; let e0 : σ → ℤ := Pi.classicalSingle i0 1
  have hfe0 : weightedCp2CharMap.faceRestrict σ e0 =
      (2 : ℤ) • (fun j : Fin 2 ↦ if j = 0 then 1 else 0) := by
    ext j; rw [LinearMap.faceRestrict_classicalSingle]
    fin_cases j <;> simp [i0, Pi.classicalSingle_eq_single]
  have heq := congrFun (LinearMap.congr_fun hr e0) i0
  rw [LinearMap.comp_apply, hfe0, map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.id_apply,
    show e0 i0 = 1 from Pi.classicalSingle_eq_same i0 1] at heq; omega

/-- Nontrivial isotropy element $t = (-1, 1, 1) \in (S^1)^3$ of `weightedCp2CharMap`. -/
@[expose] noncomputable def weightedCp2OrbifoldTorusElem : Fin 3 → Circle :=
  fun i ↦ if i = 0 then -1 else 1

/-- Coordinate evaluation formula for `weightedCp2OrbifoldTorusElem`. -/
@[simp, grind =] lemma weightedCp2OrbifoldTorusElem_apply (i : Fin 3) :
    weightedCp2OrbifoldTorusElem i = if i = 0 then -1 else 1 := rfl

/-- $t = (-1, 1, 1) \ne 1$ in `(Fin 3 → Circle)`. -/
theorem weightedCp2OrbifoldTorusElem_ne_one : weightedCp2OrbifoldTorusElem ≠ 1 := fun h ↦ by
  have h0 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg (·.1) (congrFun h 0)
  norm_num at h0

/-- $t = (-1, 1, 1)$ lies in $\ker \widehat{\Theta}_{\Lambda_{(2, 1, 1)}}$. -/
theorem weightedCp2OrbifoldTorusElem_mem_ker :
    weightedCp2OrbifoldTorusElem ∈ weightedCp2CharMap.circleTorusHom.ker := by
  rw [MonoidHom.mem_ker]; ext j; rw [LinearMap.circleTorusHom_apply, Fin.prod_univ_three]
  fin_cases j <;> simp [Pi.classicalSingle_eq_single]

/-- Point $z = (0, 0, 1) \in \mathcal{Z}_{\partial \Delta^2}$ fixed by $t = (-1, 1, 1)$. -/
@[expose] noncomputable def weightedCp2OrbifoldFixedPoint :
    momentAngleComplex (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  momentAngleFacePoint _ ({0, 1} : Set (Fin 3)) (by exact pair_zero_one_mem_bd2)

/-- Definitional unfolding of `weightedCp2OrbifoldFixedPoint`. -/
lemma weightedCp2OrbifoldFixedPoint_def : weightedCp2OrbifoldFixedPoint =
    momentAngleFacePoint _ ({0, 1} : Set (Fin 3)) (by exact pair_zero_one_mem_bd2) := rfl

/-- Coordinate evaluation formula for `weightedCp2OrbifoldFixedPoint`. -/
@[simp, grind =] lemma coe_weightedCp2OrbifoldFixedPoint_apply (i : Fin 3) :
    ((weightedCp2OrbifoldFixedPoint.1 i : unitComplexDisk) : ℂ) = if i = 2 then 1 else 0 := by
  rw [weightedCp2OrbifoldFixedPoint_def]; fin_cases i <;>
    [exact coe_momentAngleFacePoint_of_mem _ (by simp);
     exact coe_momentAngleFacePoint_of_mem _ (by simp);
     exact coe_momentAngleFacePoint_of_notMem _ (by simp)]

/-- $t = (-1, 1, 1) \in \ker \widehat{\Theta}_{\Lambda_{(2, 1, 1)}}$ fixes $z = (0, 0, 1)$. -/
theorem weightedCp2OrbifoldTorusElem_smul_fixedPoint :
    (⟨weightedCp2OrbifoldTorusElem, weightedCp2OrbifoldTorusElem_mem_ker⟩ :
      weightedCp2CharMap.circleTorusHom.ker) • weightedCp2OrbifoldFixedPoint =
      weightedCp2OrbifoldFixedPoint := by
  change weightedCp2OrbifoldTorusElem ∈
    MulAction.stabilizer (Fin 3 → Circle) weightedCp2OrbifoldFixedPoint
  rw [weightedCp2OrbifoldFixedPoint_def, stabilizer_momentAngleFacePoint, Subgroup.mem_piCoord_iff]
  intro i hi; fin_cases i <;> simp_all

/-- Negative witness for `LinearMap.IsUnimodularlySplit` on `Fin 3` over $\mathbb{Z}$. -/
theorem exists_not_isUnimodularlySplit_fin_three : ∃ Λ : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ),
    ¬ Λ.IsUnimodularlySplit (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  ⟨weightedCp2CharMap, not_isUnimodularlySplit_weightedCp2CharMap⟩

/-- Negative witness for `MonoidHom.IsCoordNonsingular` on `(Fin 3 → Circle)`. -/
theorem exists_not_isCoordNonsingular_circle_fin_three : ∃ Θ : (Fin 3 → Circle) →* (Fin 2 → Circle),
    ¬ Θ.IsCoordNonsingular (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  ⟨weightedCp2CharMap.circleTorusHom, fun h ↦ not_isUnimodularlySplit_weightedCp2CharMap
    ((weightedCp2CharMap.isCoordNonsingular_circleTorusHom_iff_isUnimodularlySplit _).mp h)⟩

/-- Standard mod-$2$ characteristic map for $\mathbb{R}P^2$ on `Fin 3`. -/
def rp2StdMod2CharMap : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := fin3RowMap 1 1

/-- Coordinate evaluation formula for `rp2StdMod2CharMap`. -/
@[simp, grind =] lemma rp2StdMod2CharMap_apply (u : Fin 3 → ZMod 2) (j : Fin 2) :
    rp2StdMod2CharMap u j = if j = 0 then u 0 + u 2 else u 1 + u 2 := by
  dsimp [rp2StdMod2CharMap, fin3RowMap]; simp

/-- `rp2StdMod2CharMap` is unimodularly split on $\partial \Delta^2$. -/
theorem isUnimodularlySplit_rp2StdMod2CharMap : rp2StdMod2CharMap.IsUnimodularlySplit
    (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
  stdSplitOfRing (1 : ZMod 2) (mul_one 1)

/-- Quotient covering map for `smallCover rp2StdMod2CharMap` over $\partial \Delta^2$. -/
theorem isQuotientCoveringMap_smallCoverProj_rp2StdMod2CharMap :
    IsQuotientCoveringMap (smallCoverProj rp2StdMod2CharMap
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal)
      rp2StdMod2CharMap.intUnitsHom.ker := isQuotientCoveringMap_smallCoverProj
    ((rp2StdMod2CharMap.isUnimodularlySplit_iff_linearIndependent _).mp
      isUnimodularlySplit_rp2StdMod2CharMap)

/-- The concrete $\mathbb{R}P^2$ small cover over $\partial \Delta^2$ is `Nontrivial`. -/
scoped instance instNontrivialSmallCoverRp2StdMod2CharMap :
    Nontrivial (smallCover rp2StdMod2CharMap
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal) := by
  have hsub {a : Fin 3} (ha : a = 0 ∨ a = 1) : ({a} : Set (Fin 3)) ∈
      (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal :=
    (AbstractSimplicialComplex.simplexBoundaryUniv (Fin 3)).faceIdeal.lower
      (by intro x hx; rcases ha with rfl | rfl <;> simp_all) pair_zero_one_mem_bd2
  have h0 := hsub (Or.inl rfl); have h1 := hsub (Or.inr rfl)
  refine ⟨smallCoverProj rp2StdMod2CharMap _ (realMomentAngleFacePoint _ {0} h0),
    smallCoverProj rp2StdMod2CharMap _ (realMomentAngleFacePoint _ {1} h1), fun heq ↦ ?_⟩
  obtain ⟨k, hk⟩ := (smallCoverProj_eq_iff rp2StdMod2CharMap _).mp heq
  have hcoord := congrArg (fun x : realMomentAngleComplex _ ↦ ((x.1 0 : Set.Icc (-1 : ℝ) 1) : ℝ)) hk
  simp only [Subgroup.smul_def, coe_smul_realMomentAngleComplex, Pi.smul_apply'] at hcoord
  rw [coe_smul_intUnits_Icc,
    coe_realMomentAngleFacePoint_of_notMem h1 (by decide : (0 : Fin 3) ∉ ({1} : Set (Fin 3))),
    coe_realMomentAngleFacePoint_of_mem h0 (Set.mem_singleton 0), mul_one] at hcoord
  rcases Int.units_eq_one_or (k.1 0) with h | h <;> simp [h] at hcoord
end FinThreeWitnesses
end TopologicalSpace
