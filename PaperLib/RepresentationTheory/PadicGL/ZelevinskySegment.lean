module

public import PaperLib.NumberTheory.LocalField.LocalFourier
public import PaperLib.RepresentationTheory.Langlands.AbelianReciprocity
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne
public import PaperLib.RepresentationTheory.PadicGL.Defs
public import PaperLib.RepresentationTheory.SmoothAdmissible.CompactInduction.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.MackeyStages
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Small.Defs

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Zelevinsky Segments, Tempered Dual, and Weil--Deligne Parameters for $\mathrm{GL}_r(F)$

Under standard Lean axioms, representation-theoretic infrastructure for $\mathrm{GL}_r(F)$ over a
non-Archimedean
local field $F$: smooth compact induction, Gelfand--Graev and mirabolic Whittaker models,
unitarity of generic and split unipotent characters, bundled `GLRep` operations, iterated
normalized parabolic induction, Zelevinsky segment representations (`IsZelevinskySegmentRep`),
functoriality of parabolic induction, Jacquet modules, and twists under equivalences, universe
lowering for irreducible representations, smallness of the tempered dual (`TemperedSpectrum`),
tempered Weil--Deligne parameters (`TemperedWeilDeligneParam`) with direct sums, and
unconditional $\mathrm{GL}_1$ base cases and segment-representation separation witnesses.

## Main declarations

* Compact induction and unitary characters: `PadicGL.compactIndCharRep`,
  `PadicGL.maxUnipotent_le_mirabolic`, `PadicGL.mirabolicGenericChar`,
  `PadicGL.gelfandGraevRep`, `PadicGL.isSmooth_gelfandGraevRep`,
  `PadicGL.mirabolicWhittakerIndRep`, `PadicGL.isSmooth_mirabolicWhittakerIndRep`,
  `PadicGL.prodMaxUnipotentSubgroup`, `PadicGL.prodGenericUnipotentChar`,
  `PadicGL.genericUnipotentChar_isUnitary`, `PadicGL.splitGenericChar_isUnitary`,
  `PadicGL.prodGenericUnipotentChar_isUnitary`.
* Bundled `GLRep` operations and Zelevinsky segments: `PadicGL.totalDeg`, `PadicGL.glCastEquiv_rfl`,
  `PadicGL.GLRep.cast`, `PadicGL.GLRep.castCompEquiv`, `PadicGL.GLRep.castRflEquiv`,
  `PadicGL.GLRep.castTransEquiv`, `PadicGL.GLRep.castCongrEquiv`, `PadicGL.GLRep.nuTwist`,
  `PadicGL.GLRep.parabolicInd`, `PadicGL.iterParabolicInd`, `PadicGL.segmentInducedList`,
  `PadicGL.totalDeg_segmentInducedList`, `PadicGL.IsZelevinskySegmentRep`,
  `PadicGL.IsZelevinskySegmentRep.of_equiv`, `PadicGL.isZelevinskySegmentRep_congr`.
* Functoriality and invariance across equivalences: `PadicGL.parabolicIndEquivOfEquiv`,
  `PadicGL.nuTwistEquivOfEquiv`, `PadicGL.dualizeRepEquivOfEquiv`,
  `PadicGL.normJacquetEquivOfEquiv`, `PadicGL.isSquareIntegrable_congr`,
  `PadicGL.isEssentiallySquareIntegrable_congr`, `PadicGL.isTempered_glRepCast`,
  `PadicGL.glRepCastParabolicIndEquiv`, `PadicGL.IsHilbertCompletionOf.of_equiv`.
* Universe-lowering, small tempered spectrum, and Weil--Deligne parameters:
  `PadicGL.exists_glRep_equiv_of_isIrreducible`, `PadicGL.TemperedDual.outRep`,
  `PadicGL.instSmallTemperedDual`, `PadicGL.TemperedSpectrum`, `PadicGL.temperedSpectrumEquiv`,
  `PadicGL.TemperedSpectrum.outRep`, `PadicGL.weilScaleChar`,
  `PadicGL.TemperedWeilDeligneCarrier`, `PadicGL.temperedWeilDeligneSetoid`,
  `PadicGL.TemperedWeilDeligneParam`, `PadicGL.prodFinLinearEquiv`, `PadicGL.repConjugate`,
  `PadicGL.repConjugateEquiv`, `PadicGL.isUnitarySmooth_prod`,
  `PadicGL.TemperedWeilDeligneParam.directSum`.
* Unconditional $\mathrm{GL}_1$ base cases and segment witnesses: `PadicGL.gl1MulEquivUnits`,
  `PadicGL.maxUnipotentSubgroup_one_eq_bot`, `PadicGL.isIrreducible_charRep`,
  `PadicGL.isSupercuspidal_gl1_of_isSmooth`, `PadicGL.whittakerSpaceCharRepGl1Equiv`,
  `PadicGL.finite_whittakerSpace_charRep_gl1`, `PadicGL.finrank_whittakerSpace_charRep_gl1`,
  `PadicGL.exists_isZelevinskySegmentRep_and_not_gl1`.
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter ValuativeRel TauCeti ContRepresentation
open scoped NNReal ENNReal TensorProduct Topology

namespace PadicGL

open PaperLib.ZelevinskyLanglands (twoBlockParabolic twoBlockLeviProj
  twoBlockLeviProj_surjective splitSuperdiagSum_def splitGenericChar)
open scoped PaperLib.ZelevinskyLanglands

universe u v

/-! ### Section 1: Compact Induction, Unitary Characters, and Whittaker Models -/

section CompactIndAndUnitary

/-- Smooth compactly induced scalar representation $\mathrm{c\text{-}Ind}_R^G(\chi)$. -/
def compactIndCharRep {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : Subgroup G) (χ : R →* ℂ) : Representation ℂ G (compactEquivSmoothSubmodule R χ) where
  toFun g₀ := (compactEquivSmoothRightLinearEquiv R χ g₀).toLinearMap
  map_one' := LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦ by
    change (f : G → ℂ) (g * 1) = (f : G → ℂ) g; rw [mul_one]
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ Subtype.ext <| funext fun g ↦ by
    change (f : G → ℂ) (g * (g₁ * g₂)) = (f : G → ℂ) (g * g₁ * g₂); rw [mul_assoc]
lemma compactIndCharRep_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : Subgroup G) (χ : R →* ℂ) (g₀ : G) :
    compactIndCharRep R χ g₀ = (compactEquivSmoothRightLinearEquiv R χ g₀).toLinearMap := rfl
@[simp, grind =] lemma coe_compactIndCharRep_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : Subgroup G) (χ : R →* ℂ) (g₀ : G)
    (f : compactEquivSmoothSubmodule R χ) (g : G) :
    (compactIndCharRep R χ g₀ f : G → ℂ) g = (f : G → ℂ) (g * g₀) := rfl

/-- The maximal upper-unipotent subgroup $N_r$ is contained in the mirabolic subgroup $Q_r$. -/
theorem maxUnipotent_le_mirabolic (R : Type*) [CommRing R] (r : ℕ) :
    AutomorphicForm.maxUnipotentSubgroup R r ≤ mirabolicSubgroup R r := by
  intro u hu
  rw [AutomorphicForm.maxUnipotentSubgroup_def,
    AutomorphicForm.mem_blockUnipotentSubgroup_iff] at hu
  rw [mem_mirabolicSubgroup_iff]; intro hr j
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  by_cases hj : j.1 = r - 1
  · have hjeq : last = j := Fin.ext hj.symm
    simpa [last, hj, hjeq, Matrix.one_apply] using hu.1 last j hjeq
  · simpa [last, hj] using hu.2.1 last j (Fin.lt_def.mpr (by dsimp [last]; omega))

/-- Restriction of the generic unipotent character $\psi_r$ to $N_r \le Q_r$. -/
def mirabolicGenericChar (R : Type*) [CommRing R] (r : ℕ) (ψ : AddChar R ℂ) :
    (AutomorphicForm.maxUnipotentSubgroup R r).subgroupOf (mirabolicSubgroup R r) →* ℂ :=
  (genericUnipotentChar R r ψ).comp
    (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_mirabolic R r)).toMonoidHom
lemma mirabolicGenericChar_def (R : Type*) [CommRing R] (r : ℕ) (ψ : AddChar R ℂ) :
    mirabolicGenericChar R r ψ =
      (genericUnipotentChar R r ψ).comp
        (Subgroup.subgroupOfEquivOfLe (maxUnipotent_le_mirabolic R r)).toMonoidHom := rfl
@[simp, grind =] lemma mirabolicGenericChar_apply (R : Type*) [CommRing R] (r : ℕ)
    (ψ : AddChar R ℂ)
    (u : (AutomorphicForm.maxUnipotentSubgroup R r).subgroupOf (mirabolicSubgroup R r)) :
    mirabolicGenericChar R r ψ u = ψ (AutomorphicForm.superdiagSum u.1.1.val) := rfl

/-- Gelfand--Graev representation $\Gamma_r = \mathrm{c\text{-}Ind}_{N_r}^{\mathrm{GL}_r}(\psi_r)$.
-/
def gelfandGraevRep (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (r : ℕ) (ψ : AddChar F ℂ) :
    Representation ℂ (GL (Fin r) F)
      (Representation.compactSmoothIndSubmodule
        (AutomorphicForm.maxUnipotentSubgroup F r) (charRep (genericUnipotentChar F r ψ))) :=
  Representation.compactSmoothInd
    (AutomorphicForm.maxUnipotentSubgroup F r) (charRep (genericUnipotentChar F r ψ))
lemma gelfandGraevRep_def (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (r : ℕ) (ψ : AddChar F ℂ) :
    gelfandGraevRep F r ψ = Representation.compactSmoothInd
      (AutomorphicForm.maxUnipotentSubgroup F r) (charRep (genericUnipotentChar F r ψ)) := rfl
@[simp, grind =] lemma coe_gelfandGraevRep_apply {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) (ψ : AddChar F ℂ) (g₀ : GL (Fin r) F)
    (f : Representation.compactSmoothIndSubmodule
      (AutomorphicForm.maxUnipotentSubgroup F r) (charRep (genericUnipotentChar F r ψ)))
    (g : GL (Fin r) F) :
    (gelfandGraevRep F r ψ g₀ f : GL (Fin r) F → ℂ) g = (f : GL (Fin r) F → ℂ) (g * g₀) := rfl
/-- The Gelfand--Graev representation `gelfandGraevRep F r ψ` is smooth. -/
theorem isSmooth_gelfandGraevRep (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (r : ℕ) (ψ : AddChar F ℂ) : (gelfandGraevRep F r ψ).IsSmooth :=
  Representation.isSmooth_compactSmoothInd _ _

/-- Mirabolic Whittaker compactly induced rep $\mathrm{c\text{-}Ind}_{N_r}^{Q_r}(\psi_r)$. -/
def mirabolicWhittakerIndRep (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (r : ℕ) (ψ : AddChar F ℂ) :
    Representation ℂ (mirabolicSubgroup F r)
      (Representation.compactSmoothIndSubmodule
        ((AutomorphicForm.maxUnipotentSubgroup F r).subgroupOf (mirabolicSubgroup F r))
        (charRep (mirabolicGenericChar F r ψ))) :=
  Representation.compactSmoothInd
    ((AutomorphicForm.maxUnipotentSubgroup F r).subgroupOf (mirabolicSubgroup F r))
    (charRep (mirabolicGenericChar F r ψ))
lemma mirabolicWhittakerIndRep_def (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (r : ℕ) (ψ : AddChar F ℂ) :
    mirabolicWhittakerIndRep F r ψ = Representation.compactSmoothInd
      ((AutomorphicForm.maxUnipotentSubgroup F r).subgroupOf (mirabolicSubgroup F r))
      (charRep (mirabolicGenericChar F r ψ)) := rfl
@[simp, grind =] lemma coe_mirabolicWhittakerIndRep_apply {F : Type u} [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] (r : ℕ) (ψ : AddChar F ℂ)
    (q₀ : mirabolicSubgroup F r)
    (f : Representation.compactSmoothIndSubmodule
      ((AutomorphicForm.maxUnipotentSubgroup F r).subgroupOf (mirabolicSubgroup F r))
      (charRep (mirabolicGenericChar F r ψ)))
    (q : mirabolicSubgroup F r) :
    (mirabolicWhittakerIndRep F r ψ q₀ f : mirabolicSubgroup F r → ℂ) q =
      (f : mirabolicSubgroup F r → ℂ) (q * q₀) := rfl
/-- The mirabolic Whittaker compactly induced representation is smooth. -/
theorem isSmooth_mirabolicWhittakerIndRep (F : Type u) [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (r : ℕ) (ψ : AddChar F ℂ) :
    (mirabolicWhittakerIndRep F r ψ).IsSmooth :=
  Representation.isSmooth_compactSmoothInd _ _

/-- Product Levi unipotent subgroup $N_a \times N_b \le \mathrm{GL}_a \times \mathrm{GL}_b$. -/
def prodMaxUnipotentSubgroup (F : Type u) [Field F] (a b : ℕ) :
    Subgroup (GL (Fin a) F × GL (Fin b) F) :=
  (AutomorphicForm.maxUnipotentSubgroup F a).prod (AutomorphicForm.maxUnipotentSubgroup F b)
lemma prodMaxUnipotentSubgroup_def (F : Type u) [Field F] (a b : ℕ) :
    prodMaxUnipotentSubgroup F a b =
      (AutomorphicForm.maxUnipotentSubgroup F a).prod
        (AutomorphicForm.maxUnipotentSubgroup F b) := rfl
@[simp, grind =] lemma mem_prodMaxUnipotentSubgroup_iff {F : Type u} [Field F] {a b : ℕ}
    {g : GL (Fin a) F × GL (Fin b) F} :
    g ∈ prodMaxUnipotentSubgroup F a b ↔
      g.1 ∈ AutomorphicForm.maxUnipotentSubgroup F a ∧
        g.2 ∈ AutomorphicForm.maxUnipotentSubgroup F b := Iff.rfl

/-- Product Levi generic character $\psi_a \boxtimes \psi_b$ on $N_a(F) \times N_b(F)$. -/
def prodGenericUnipotentChar (F : Type u) [Field F] (a b : ℕ) (ψ : AddChar F ℂ) :
    prodMaxUnipotentSubgroup F a b →* ℂ :=
  let p₁ : prodMaxUnipotentSubgroup F a b →* AutomorphicForm.maxUnipotentSubgroup F a :=
    { toFun u := ⟨u.1.1, u.2.1⟩, map_one' := rfl, map_mul' _ _ := rfl }
  let p₂ : prodMaxUnipotentSubgroup F a b →* AutomorphicForm.maxUnipotentSubgroup F b :=
    { toFun u := ⟨u.1.2, u.2.2⟩, map_one' := rfl, map_mul' _ _ := rfl }
  ((genericUnipotentChar F a ψ).comp p₁) * ((genericUnipotentChar F b ψ).comp p₂)
lemma prodGenericUnipotentChar_def {F : Type u} [Field F] (a b : ℕ) (ψ : AddChar F ℂ)
    (u : prodMaxUnipotentSubgroup F a b) :
    prodGenericUnipotentChar F a b ψ u =
      genericUnipotentChar F a ψ ⟨u.1.1, u.2.1⟩ *
        genericUnipotentChar F b ψ ⟨u.1.2, u.2.2⟩ := rfl
@[simp, grind =] lemma prodGenericUnipotentChar_apply {F : Type u} [Field F] (a b : ℕ)
    (ψ : AddChar F ℂ) (u : prodMaxUnipotentSubgroup F a b) :
    prodGenericUnipotentChar F a b ψ u =
      genericUnipotentChar F a ψ ⟨u.1.1, u.2.1⟩ *
        genericUnipotentChar F b ψ ⟨u.1.2, u.2.2⟩ := rfl

section UnitaryChars
variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

private theorem continuous_finsetSum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsTopologicalRing F] in
private theorem continuous_glEntry {r : ℕ} (i j : Fin r) :
    Continuous fun g : GL (Fin r) F ↦ g.val i j :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (Units.continuous_val : Continuous fun g : GL (Fin r) F ↦ g.val))

/-- The generic unipotent character $\psi_r : N_r(F) \to \mathbb{C}^\times$ is unitary. -/
theorem genericUnipotentChar_isUnitary (r : ℕ) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) : IsUnitaryChar (genericUnipotentChar F r ψ) := by
  refine ⟨hψ.1.comp ?_, fun _ ↦ hψ.2.1 _⟩
  simp only [AutomorphicForm.superdiagSum_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_glEntry i j).comp continuous_subtype_val

/-- The split generic unipotent character $\psi_{a,b} : N_{a+b}(F) \to \mathbb{C}^\times$ is
unitary. -/
theorem splitGenericChar_isUnitary (a b : ℕ) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) : IsUnitaryChar (splitGenericChar (R := F) a b ψ) := by
  refine ⟨hψ.1.comp ?_, fun _ ↦ hψ.2.1 _⟩
  simp only [splitSuperdiagSum_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_glEntry i j).comp continuous_subtype_val

/-- The product Levi generic character $\psi_a \boxtimes \psi_b$ is unitary. -/
theorem prodGenericUnipotentChar_isUnitary (a b : ℕ) {ψ : AddChar F ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) : IsUnitaryChar (prodGenericUnipotentChar F a b ψ) := by
  have ha := genericUnipotentChar_isUnitary (F := F) a hψ
  have hb := genericUnipotentChar_isUnitary (F := F) b hψ
  refine ⟨?_, fun u ↦ by rw [prodGenericUnipotentChar_apply, norm_mul, ha.2, hb.2, one_mul]⟩
  exact (ha.1.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)).mul
    (hb.1.comp (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
end UnitaryChars
end CompactIndAndUnitary

/-! ### Section 2: Bundled `GLRep` Operations, Segments, and Functoriality -/

section GLRepOps
variable {F : Type u} [Field F]

/-- Total degree $\sum_i r_i$ of a list of bundled $\mathrm{GL}_{r_i}(F)$-representations. -/
def totalDeg (L : List (Sigma (GLRep F))) : ℕ := (L.map Sigma.fst).sum
lemma totalDeg_def (L : List (Sigma (GLRep F))) : totalDeg L = (L.map Sigma.fst).sum := rfl
@[simp, grind =] lemma totalDeg_nil : totalDeg (F := F) [] = 0 := rfl
@[simp, grind =] lemma totalDeg_cons (x : Sigma (GLRep F)) (L : List (Sigma (GLRep F))) :
    totalDeg (x :: L) = x.1 + totalDeg L := rfl
/-- Total degree is additive under list concatenation. -/
lemma totalDeg_append (L₁ L₂ : List (Sigma (GLRep F))) :
    totalDeg (L₁ ++ L₂) = totalDeg L₁ + totalDeg L₂ := by
  simp [totalDeg, List.map_append, List.sum_append]

/-- Casting along a reflexive degree equality `h : m = m` acts as the identity on
$\mathrm{GL}_m(F)$. -/
theorem glCastEquiv_rfl {m : ℕ} (h : m = m) (g : GL (Fin m) F) : glCastEquiv h g = g := by
  apply Units.ext; ext i j
  change ((Equiv.reindexGL (finCongr h) F g : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i j = _
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply]; rfl

/-- Transport a bundled `GLRep F m` along a degree equality `h : m = n`. -/
def GLRep.cast {m n : ℕ} (h : m = n) (π : GLRep F m) : GLRep F n where
  Carrier := π.Carrier; addCommGroup := π.addCommGroup; module := π.module
  rep := π.rep.comp (glCastEquiv h.symm).toMonoidHom
lemma GLRep.cast_rep {m n : ℕ} (h : m = n) (π : GLRep F m) :
    (π.cast h).rep = π.rep.comp (glCastEquiv h.symm).toMonoidHom := rfl
@[simp] lemma GLRep.cast_rfl {m : ℕ} (π : GLRep F m) : (π.cast rfl).rep = π.rep := by
  ext g v; change π.rep (glCastEquiv rfl g) v = π.rep g v; rw [glCastEquiv_rfl]

/-- Equivalence between `π.rep` and `(π.cast h).rep` pulled back along `glCastEquiv h`. -/
def GLRep.castCompEquiv {m n : ℕ} (h : m = n) (π : GLRep F m) :
    π.rep.Equiv ((π.cast h).rep.comp (glCastEquiv h).toMonoidHom) where
  toLinearEquiv := LinearEquiv.refl ℂ π.Carrier
  isIntertwining' g := LinearMap.ext fun v ↦ by
    subst h; change π.rep g v = π.rep (glCastEquiv rfl (glCastEquiv rfl g)) v
    rw [glCastEquiv_rfl, glCastEquiv_rfl]

/-- Equivalence between `(π.cast h).rep` and `π.rep` for a reflexive degree equality `h : m = m`.
-/
def GLRep.castRflEquiv {m : ℕ} (h : m = m) (π : GLRep F m) : (π.cast h).rep.Equiv π.rep where
  toLinearEquiv := LinearEquiv.refl ℂ π.Carrier
  isIntertwining' g := LinearMap.ext fun v ↦ by
    change π.rep (glCastEquiv h.symm g) v = π.rep g v; rw [glCastEquiv_rfl]

/-- Transitivity equivalence for iterated `GLRep.cast`. -/
def GLRep.castTransEquiv {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (π : GLRep F a) :
    ((π.cast h₁).cast h₂).rep.Equiv (π.cast (h₁.trans h₂)).rep := by
  subst h₁; subst h₂
  exact (GLRep.castRflEquiv rfl _).trans
    ((GLRep.castRflEquiv rfl _).trans (GLRep.castRflEquiv rfl _).symm)

/-- Congruence of `GLRep.cast` under representation equivalences. -/
def GLRep.castCongrEquiv {m n : ℕ} (h : m = n) {π₁ π₂ : GLRep F m} (e : π₁.rep.Equiv π₂.rep) :
    (π₁.cast h).rep.Equiv (π₂.cast h).rep := by
  subst h; exact (GLRep.castRflEquiv rfl _).trans (e.trans (GLRep.castRflEquiv rfl _).symm)

private theorem isIrreducible_congr_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W} (e : π₁.Equiv π₂) :
    π₁.IsIrreducible ↔ π₂.IsIrreducible := by
  let iso : Subrepresentation π₁ ≃o Subrepresentation π₂ :=
    { toFun S := ⟨S.toSubmodule.map e.toLinearMap, fun g _ ↦ by
        rintro ⟨v, hv, rfl⟩; exact ⟨π₁ g v, S.apply_mem_toSubmodule g hv,
          Representation.IntertwiningMap.isIntertwining π₁ π₂ e.toIntertwiningMap g v⟩⟩
      invFun S := ⟨S.toSubmodule.map e.symm.toLinearMap, fun g _ ↦ by
        rintro ⟨w, hw, rfl⟩; exact ⟨π₂ g w, S.apply_mem_toSubmodule g hw,
          Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g w⟩⟩
      left_inv S := Subrepresentation.toSubmodule_injective <| by ext v; simp [Submodule.mem_map]
      right_inv S := Subrepresentation.toSubmodule_injective <| by ext w; simp [Submodule.mem_map]
      map_rel_iff' := fun {S₁ S₂} ↦
        ⟨fun hle v hv ↦ by obtain ⟨v', hv', heq⟩ := hle ⟨v, hv, rfl⟩
                           exact (e.injective heq) ▸ hv', Submodule.map_mono⟩ }
  exact OrderIso.isSimpleOrder_iff iso

/-- Functorial equivalence on `#`-dualized representations induced by an equivalence `e`. -/
def dualizeRepEquivOfEquiv {r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin r) F) V} {π₂ : Representation ℂ (GL (Fin r) F) W}
    (e : π₁.Equiv π₂) : (dualizeRep π₁).Equiv (dualizeRep π₂) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' g := LinearMap.ext fun v ↦
    Representation.IntertwiningMap.isIntertwining π₁ π₂ e.toIntertwiningMap
      (antiDiagInvTranspose g) v

/-- Square-integrability is invariant under representation equivalences. -/
theorem isSquareIntegrable_congr [TopologicalSpace F] [IsTopologicalRing F] {r : ℕ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin r) F) V} {π₂ : Representation ℂ (GL (Fin r) F) W}
    (e : π₁.Equiv π₂) : IsSquareIntegrable π₁ ↔ IsSquareIntegrable π₂ := by
  rw [isSquareIntegrable_iff, isSquareIntegrable_iff, e.isSmooth_iff,
    isIrreducible_congr_equiv e, isUnitarySmooth_congr e, matrixCoeffModCenterLp_congr e 2]

section LocalFieldOps
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Functorial equivalence on $\nu^s$-twists induced by a representation equivalence `e`. -/
noncomputable def nuTwistEquivOfEquiv {r : ℕ} (s : ℂ) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin r) F) V} {π₂ : Representation ℂ (GL (Fin r) F) W}
    (e : π₁.Equiv π₂) : (nuTwist s π₁).Equiv (nuTwist s π₂) where
  toLinearEquiv := e.toLinearEquiv
  isIntertwining' g := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, nuTwist_apply, LinearMap.smul_apply, map_smul]
    exact congrArg ((nuComplexChar F r s g : ℂ) • ·)
      (Representation.IntertwiningMap.isIntertwining π₁ π₂ e.toIntertwiningMap g v)

/-- Essential square-integrability is invariant under representation equivalences. -/
theorem isEssentiallySquareIntegrable_congr {r : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin r) F) V} {π₂ : Representation ℂ (GL (Fin r) F) W}
    (e : π₁.Equiv π₂) : IsEssentiallySquareIntegrable π₁ ↔ IsEssentiallySquareIntegrable π₂ := by
  rw [isEssentiallySquareIntegrable_iff, isEssentiallySquareIntegrable_iff, e.isSmooth_iff,
    isIrreducible_congr_equiv e]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun s ↦ matrixCoeffModCenterLp_congr (nuTwistEquivOfEquiv (s : ℂ) e) 2

/-- Functorial equivalence on normalized two-block Jacquet modules induced by an equivalence `e`.
-/
noncomputable def normJacquetEquivOfEquiv {a b : ℕ} {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π₁ : Representation ℂ (GL (Fin (a + b)) F) V}
    {π₂ : Representation ℂ (GL (Fin (a + b)) F) W}
    (e : π₁.Equiv π₂) : (normJacquet a b π₁).Equiv (normJacquet a b π₂) :=
  let fwd := e.toIntertwiningMap.jacquetMap (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
    (twoBlockLeviProj_surjective F a b) (twoBlockModularSqrtUnit F a b)
  let bwd := e.symm.toIntertwiningMap.jacquetMap (twoBlockParabolic F a b) (twoBlockLeviProj F a b)
    (twoBlockLeviProj_surjective F a b) (twoBlockModularSqrtUnit F a b)
  { toIntertwiningMap := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      have h : bwd.comp fwd = Representation.IntertwiningMap.id (normJacquet a b π₁) := by
        rw [← Representation.IntertwiningMap.jacquetMap_comp]
        have hcomp : e.symm.toIntertwiningMap.comp e.toIntertwiningMap =
            Representation.IntertwiningMap.id π₁ := by
          ext v; exact e.symm_apply_apply v
        rw [hcomp, Representation.IntertwiningMap.jacquetMap_id]; rfl
      exact congrFun (congrArg DFunLike.coe h) x
    right_inv := fun y ↦ by
      have h : fwd.comp bwd = Representation.IntertwiningMap.id (normJacquet a b π₂) := by
        rw [← Representation.IntertwiningMap.jacquetMap_comp]
        have hcomp : e.toIntertwiningMap.comp e.symm.toIntertwiningMap =
            Representation.IntertwiningMap.id π₂ := by
          ext w; exact e.apply_symm_apply w
        rw [hcomp, Representation.IntertwiningMap.jacquetMap_id]; rfl
      exact congrFun (congrArg DFunLike.coe h) y }

/-- Twist a bundled `GLRep F r` by $\nu^s$. -/
noncomputable def GLRep.nuTwist {r : ℕ} (s : ℂ) (π : GLRep F r) : GLRep F r where
  Carrier := π.Carrier; addCommGroup := π.addCommGroup; module := π.module
  rep := PadicGL.nuTwist s π.rep
@[simp, grind =] lemma GLRep.nuTwist_rep {r : ℕ} (s : ℂ) (π : GLRep F r) :
    (π.nuTwist s).rep = PadicGL.nuTwist s π.rep := rfl

/-- Bundled normalized parabolic induction $\sigma_1 \times \sigma_2$ on `GLRep`. -/
noncomputable def GLRep.parabolicInd {a b : ℕ} (σ₁ : GLRep F a) (σ₂ : GLRep F b) :
    GLRep F (a + b) where
  Carrier := Representation.smoothParabolicIndSubmodule (twoBlockParabolic F a b)
    (twoBlockLeviProj F a b) (twoBlockModularSqrtUnit F a b) (extTensor σ₁.rep σ₂.rep)
  addCommGroup := inferInstance; module := inferInstance
  rep := PadicGL.parabolicInd σ₁.rep σ₂.rep
@[simp, grind =] lemma GLRep.parabolicInd_rep {a b : ℕ} (σ₁ : GLRep F a) (σ₂ : GLRep F b) :
    (σ₁.parabolicInd σ₂).rep = PadicGL.parabolicInd σ₁.rep σ₂.rep := rfl

/-- Iterated normalized parabolic induction $\sigma_1 \times \cdots \times \sigma_t$. -/
noncomputable def iterParabolicInd : (L : List (Sigma (GLRep F))) → GLRep F (totalDeg L)
  | [] => ⟨ULift.{u} ℂ, inferInstance, inferInstance, Representation.trivial ℂ _ _⟩
  | [x] => x.2
  | x :: y :: rest => x.2.parabolicInd (iterParabolicInd (y :: rest))
@[simp] lemma iterParabolicInd_singleton (x : Sigma (GLRep F)) : iterParabolicInd [x] = x.2 := rfl

/-- Ordered list of segment twists $[\nu^a \rho, \nu^{a+1} \rho, \dots, \nu^{a+k-1} \rho]$. -/
noncomputable def segmentInducedList {d : ℕ} (ρ : GLRep F d) (a : ℂ) (k : ℕ) :
    List (Sigma (GLRep F)) :=
  (List.range k).map fun j : ℕ ↦ ⟨d, ρ.nuTwist (a + (j : ℂ))⟩
lemma segmentInducedList_def {d : ℕ} (ρ : GLRep F d) (a : ℂ) (k : ℕ) :
    segmentInducedList ρ a k = (List.range k).map fun j : ℕ ↦ ⟨d, ρ.nuTwist (a + (j : ℂ))⟩ := rfl
@[simp, grind =] lemma length_segmentInducedList {d : ℕ} (ρ : GLRep F d) (a : ℂ) (k : ℕ) :
    (segmentInducedList ρ a k).length = k := by simp [segmentInducedList]

/-- Total degree of `segmentInducedList ρ a k` equals $d \cdot k$. -/
theorem totalDeg_segmentInducedList {d : ℕ} (ρ : GLRep F d) (a : ℂ) (k : ℕ) :
    totalDeg (segmentInducedList ρ a k) = d * k := by
  have hmap : (segmentInducedList ρ a k).map Sigma.fst = List.replicate k d := by
    apply List.ext_getElem (by simp [segmentInducedList])
    intro i hi₁ hi₂; simp [segmentInducedList]
  rw [totalDeg, hmap, List.sum_replicate, smul_eq_mul, mul_comm]

/-- A representation $\delta$ of $\mathrm{GL}_{dk}(F)$ is a **Zelevinsky generalized Steinberg
representation** $\mathrm{St}([\nu^a \rho, \dots, \nu^{a+k-1} \rho])$ if it is smooth,
irreducible, and arises as a quotient of $\nu^a \rho \times \cdots \times \nu^{a+k-1} \rho$. -/
def IsZelevinskySegmentRep {d k : ℕ} (ρ : GLRep F d) (a : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * k)) F) V) : Prop :=
  δ.IsSmooth ∧ δ.IsIrreducible ∧
    ∃ f : Representation.IntertwiningMap
      ((iterParabolicInd (segmentInducedList ρ a k)).cast
        (totalDeg_segmentInducedList ρ a k)).rep δ,
      Function.Surjective f
lemma isZelevinskySegmentRep_def {d k : ℕ} (ρ : GLRep F d) (a : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * k)) F) V) :
    IsZelevinskySegmentRep ρ a δ =
      (δ.IsSmooth ∧ δ.IsIrreducible ∧
        ∃ f : Representation.IntertwiningMap
          ((iterParabolicInd (segmentInducedList ρ a k)).cast
            (totalDeg_segmentInducedList ρ a k)).rep δ,
          Function.Surjective f) := rfl
@[simp, grind =] theorem isZelevinskySegmentRep_iff {d k : ℕ} (ρ : GLRep F d) (a : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ (GL (Fin (d * k)) F) V) :
    IsZelevinskySegmentRep ρ a δ ↔
      δ.IsSmooth ∧ δ.IsIrreducible ∧
        ∃ f : Representation.IntertwiningMap
          ((iterParabolicInd (segmentInducedList ρ a k)).cast
            (totalDeg_segmentInducedList ρ a k)).rep δ,
          Function.Surjective f := Iff.rfl

/-- `IsZelevinskySegmentRep` transfers along representation equivalences. -/
theorem IsZelevinskySegmentRep.of_equiv {d k : ℕ} {ρ : GLRep F d} {a : ℂ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {δ₁ : Representation ℂ (GL (Fin (d * k)) F) V}
    {δ₂ : Representation ℂ (GL (Fin (d * k)) F) W}
    (h : IsZelevinskySegmentRep ρ a δ₁) (e : δ₁.Equiv δ₂) : IsZelevinskySegmentRep ρ a δ₂ := by
  obtain ⟨hsm, hirr, f, hf⟩ := h
  exact ⟨hsm.of_equiv e, (isIrreducible_congr_equiv e).mp hirr,
    e.toIntertwiningMap.comp f, e.surjective.comp hf⟩

/-- `IsZelevinskySegmentRep` is invariant under representation equivalences. -/
theorem isZelevinskySegmentRep_congr {d k : ℕ} {ρ : GLRep F d} {a : ℂ}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {δ₁ : Representation ℂ (GL (Fin (d * k)) F) V}
    {δ₂ : Representation ℂ (GL (Fin (d * k)) F) W} (e : δ₁.Equiv δ₂) :
    IsZelevinskySegmentRep ρ a δ₁ ↔ IsZelevinskySegmentRep ρ a δ₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Functorial equivalence on normalized parabolic induction induced by equivalences on factors. -/
noncomputable def parabolicIndEquivOfEquiv {a b : ℕ}
    {V₁ W₁ V₂ W₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W₂] [Module ℂ W₂]
    {σ₁ : Representation ℂ (GL (Fin a) F) V₁} {τ₁ : Representation ℂ (GL (Fin a) F) W₁}
    {σ₂ : Representation ℂ (GL (Fin b) F) V₂} {τ₂ : Representation ℂ (GL (Fin b) F) W₂}
    (e₁ : σ₁.Equiv τ₁) (e₂ : σ₂.Equiv τ₂) : (parabolicInd σ₁ σ₂).Equiv (parabolicInd τ₁ τ₂) := by
  let eT := TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv
  have heT : ∀ (m : GL (Fin a) F × GL (Fin b) F) (z : V₁ ⊗[ℂ] V₂),
      eT (extTensor σ₁ σ₂ m z) = extTensor τ₁ τ₂ m (eT z) := fun m z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v₁ v₂ =>
      change eT (Representation.externalTensor σ₁ σ₂ m (v₁ ⊗ₜ[ℂ] v₂)) =
        Representation.externalTensor τ₁ τ₂ m (eT (v₁ ⊗ₜ[ℂ] v₂))
      rw [Representation.externalTensor_apply_tmul, TensorProduct.congr_tmul,
        TensorProduct.congr_tmul, Representation.externalTensor_apply_tmul]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·)
        (Representation.IntertwiningMap.isIntertwining _ _ e₁.toIntertwiningMap m.1 v₁)
        (Representation.IntertwiningMap.isIntertwining _ _ e₂.toIntertwiningMap m.2 v₂)
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have heT_symm : ∀ (m : GL (Fin a) F × GL (Fin b) F) (z : W₁ ⊗[ℂ] W₂),
      eT.symm (extTensor τ₁ τ₂ m z) = extTensor σ₁ σ₂ m (eT.symm z) := fun m z ↦ by
    apply eT.injective; rw [eT.apply_symm_apply, heT, eT.apply_symm_apply]
  refine {
    toLinearEquiv :=
      { toFun f := ⟨fun g ↦ eT (f.1 g),
          fun p g ↦ by dsimp only; rw [f.2.1 p g, Units.smul_def, map_smul, ← Units.smul_def, heT],
          by obtain ⟨K, hK⟩ := f.2.2; exact ⟨K, fun x hx g ↦ congrArg eT (hK x hx g)⟩⟩
        invFun f := ⟨fun g ↦ eT.symm (f.1 g),
          fun p g ↦ by
            dsimp only; rw [f.2.1 p g, Units.smul_def, map_smul, ← Units.smul_def, heT_symm],
          by obtain ⟨K, hK⟩ := f.2.2; exact ⟨K, fun x hx g ↦ congrArg eT.symm (hK x hx g)⟩⟩
        map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add eT _ _
        map_smul' _ _ := Subtype.ext <| funext fun _ ↦ map_smul eT _ _
        left_inv _ := Subtype.ext <| funext fun _ ↦ eT.symm_apply_apply _
        right_inv _ := Subtype.ext <| funext fun _ ↦ eT.apply_symm_apply _ }
    isIntertwining' _ := LinearMap.ext fun _ ↦ Subtype.ext rfl }

/-- Temperedness is preserved by `GLRep.cast`. -/
theorem isTempered_glRepCast {m n : ℕ} (h : m = n) (π : GLRep F m)
    (hπ : IsTempered π.rep) : IsTempered (π.cast h).rep := by
  subst h; exact (isTempered_congr (GLRep.castRflEquiv rfl π)).mpr hπ

/-- Equivalence intertwining `GLRep.cast` with `parabolicInd`. -/
noncomputable def glRepCastParabolicIndEquiv {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (σ₁ : GLRep F a₁) (σ₂ : GLRep F b₁) :
    ((σ₁.parabolicInd σ₂).cast (congrArg₂ (· + ·) ha hb)).rep.Equiv
      (parabolicInd (σ₁.cast ha).rep (σ₂.cast hb).rep) := by
  subst ha; subst hb
  exact (GLRep.castRflEquiv rfl _).trans
    (parabolicIndEquivOfEquiv (GLRep.castRflEquiv rfl σ₁).symm (GLRep.castRflEquiv rfl σ₂).symm)
end LocalFieldOps
end GLRepOps

/-! ### Section 3: Universe Lowering, Tempered Spectrum, and Weil--Deligne Parameters -/

section TemperedDualSmallAndWD

/-- Hilbert completion compatibility transfers along equivalences of smooth representations. -/
theorem IsHilbertCompletionOf.of_equiv {G V W H : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π₁ : Representation ℂ G V} {π₂ : Representation ℂ G W} {πH : ContRepresentation ℂ G H}
    (e : π₁.Equiv π₂) (h : IsHilbertCompletionOf π₁ πH) : IsHilbertCompletionOf π₂ πH := by
  obtain ⟨huni, ι, hinj, hdense, heq⟩ := h
  refine ⟨huni, ι.comp e.symm.toLinearMap, hinj.comp e.symm.injective, ?_, fun g w ↦ ?_⟩
  · have hrange : Set.range (ι.comp e.symm.toLinearMap) = Set.range ι := by
      ext y; simp only [Set.mem_range, LinearMap.comp_apply]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, hw⟩, fun ⟨v, hv⟩ ↦ ⟨e v, by simp [hv]⟩⟩
    rwa [hrange]
  · change πH g (ι (e.symm w)) = ι (e.symm (π₂ g w))
    rw [heq g (e.symm w)]
    exact congrArg ι
      (Representation.IntertwiningMap.isIntertwining π₂ π₁ e.symm.toIntertwiningMap g w).symm

private theorem exists_subrep_leftRegular_equiv {G : Type u} {V : Type v} [Group G]
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} (hirr : π.IsIrreducible) :
    ∃ W : Subrepresentation (Representation.leftRegular ℂ G), Nonempty (W.quotient.Equiv π) := by
  have htop_ne : (⊤ : Subrepresentation π) ≠ ⊥ := top_ne_bot
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ≠ 0 := by
    by_contra hall; push Not at hall
    exact htop_ne (Subrepresentation.toSubmodule_injective <| by ext v; simp [hall v])
  let φ : Representation.IntertwiningMap (Representation.leftRegular ℂ G) π :=
    { toLinearMap := (LinearMap.applyₗ v₀).comp π.asAlgebraHom.toLinearMap
      isIntertwining' g := LinearMap.ext fun x ↦ by
        change π.asAlgebraHom (Representation.leftRegular ℂ G g x) v₀ = π g (π.asAlgebraHom x v₀)
        have hmul : Representation.leftRegular ℂ G g x = MonoidAlgebra.of ℂ G g * x := by
          have h1 := Representation.asAlgebraHom_ofMulAction_smul_eq_mul (k := ℂ) (G := G)
            (MonoidAlgebra.of ℂ G g) x
          rw [← (Representation.asAlgebraHom_of (Representation.ofMulAction ℂ G G) g)]; exact h1
        rw [hmul, map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_of] }
  let R : Subrepresentation π :=
    ⟨LinearMap.range φ.toLinearMap, fun g _ ↦ by
      rintro ⟨x, rfl⟩; exact ⟨_, Representation.IntertwiningMap.isIntertwining _ _ φ g x⟩⟩
  have hR_ne : R ≠ ⊥ := fun hbot ↦ by
    have hv : v₀ ∈ R.toSubmodule := ⟨1, by change π.asAlgebraHom 1 v₀ = v₀; simp⟩
    exact hv₀ (by simpa using (hbot ▸ hv : v₀ ∈ (⊥ : Subrepresentation π).toSubmodule))
  have hsurj : Function.Surjective φ.toLinearMap := fun v ↦ by
    have htop : R = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top R).resolve_left hR_ne
    change v ∈ R.toSubmodule; rw [htop]; trivial
  let K : Subrepresentation (Representation.leftRegular ℂ G) :=
    ⟨LinearMap.ker φ.toLinearMap, fun g x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢; change φ (Representation.leftRegular ℂ G g x) = 0
      rw [Representation.IntertwiningMap.isIntertwining _ _ φ g x]
      change π g (φ.toLinearMap x) = 0; rw [hx, map_zero]⟩
  refine ⟨K, ⟨{
    toLinearEquiv := (Submodule.quotEquivOfEq _ _ rfl).trans
      (φ.toLinearMap.quotKerEquivOfSurjective hsurj)
    isIntertwining' g := LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with
      | _ x => exact Representation.IntertwiningMap.isIntertwining _ _ φ g x }⟩⟩

/-- **Under standard Lean axioms, universe-lowering for irreducible representations**: any
irreducible representation
of $\mathrm{GL}_r(F)$ on an arbitrary universe carrier `V : Type v` is equivalent to a bundled
`GLRep F r` whose carrier lives in `Type u`. -/
theorem exists_glRep_equiv_of_isIrreducible {F : Type u} [Field F] {r : ℕ}
    {V : Type v} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin r) F) V}
    (hirr : π.IsIrreducible) :
    ∃ σ : GLRep F r, Nonempty (σ.rep.Equiv π) := by
  obtain ⟨W, ⟨e⟩⟩ := exists_subrep_leftRegular_equiv hirr
  exact ⟨⟨MonoidAlgebra ℂ (GL (Fin r) F) ⧸ W.toSubmodule,
    inferInstance, inferInstance, W.quotient⟩, ⟨e⟩⟩

section TemperedDualAPI
variable {F : Type u} [Field F] [TopologicalSpace F]

/-- Chosen representative smooth representation for a class `x : TemperedDual F r`. -/
noncomputable def TemperedDual.outRep {r : ℕ} (x : TemperedDual F r) :
    Representation ℂ (GL (Fin r) F) x.out.1.1.Carrier := x.out.1.1.rep
/-- The representative `x.outRep` of a class in `TemperedDual F r` is smooth. -/
theorem TemperedDual.outRep_isSmooth {r : ℕ} (x : TemperedDual F r) : x.outRep.IsSmooth := x.out.1.2
/-- The representative `x.outRep` of a class in `TemperedDual F r` is irreducible. -/
theorem TemperedDual.outRep_isIrreducible {r : ℕ} (x : TemperedDual F r) :
    x.outRep.IsIrreducible := x.out.2.1
/-- The representative `x.outRep` of a class in `TemperedDual F r` is tempered. -/
theorem TemperedDual.outRep_isTempered {r : ℕ} (x : TemperedDual F r) : IsTempered x.outRep :=
  x.out.2.2

variable (F) [IsTopologicalRing F] in
/-- **Under standard Lean axioms, smallness of the tempered dual**: `TemperedDual F r` is
`Small.{u}`. -/
instance instSmallTemperedDual (r : ℕ) : Small.{u} (TemperedDual F r) := by
  let S : Type u :=
    { W : Subrepresentation (Representation.leftRegular ℂ (GL (Fin r) F)) //
      W.quotient.IsSmooth ∧ W.quotient.IsIrreducible ∧ IsTempered W.quotient }
  let f : S → TemperedDual F r := fun W ↦
    TemperedDual.mk ⟨⟨⟨MonoidAlgebra ℂ (GL (Fin r) F) ⧸ W.1.toSubmodule,
      inferInstance, inferInstance, W.1.quotient⟩, W.2.1⟩, W.2.2.1, W.2.2.2⟩
  refine small_of_surjective (f := f) fun x ↦ ?_
  induction x using Quotient.inductionOn' with
  | h π =>
    obtain ⟨W, ⟨e⟩⟩ := exists_subrep_leftRegular_equiv π.2.1
    exact ⟨⟨W, e.isSmooth_iff.mpr π.1.2, (isIrreducible_congr_equiv e).mpr π.2.1,
      (isTempered_congr e).mpr π.2.2⟩, Quotient.sound' ⟨e⟩⟩

variable (F) [IsTopologicalRing F] in
/-- Universe-shrunk tempered dual $\Pi_{\mathrm{temp}}(\mathrm{GL}_r(F))$ in `Type u`. -/
noncomputable abbrev TemperedSpectrum (r : ℕ) : Type u := Shrink.{u} (TemperedDual F r)
variable (F) [IsTopologicalRing F] in
/-- Canonical bijection `TemperedDual F r ≃ TemperedSpectrum F r`. -/
noncomputable def temperedSpectrumEquiv (r : ℕ) : TemperedDual F r ≃ TemperedSpectrum F r :=
  equivShrink (TemperedDual F r)
/-- Chosen representative smooth representation for `x : TemperedSpectrum F r`. -/
noncomputable def TemperedSpectrum.outRep [IsTopologicalRing F] {r : ℕ} (x : TemperedSpectrum F r) :
    Representation ℂ (GL (Fin r) F) ((temperedSpectrumEquiv F r).symm x).out.1.1.Carrier :=
  ((temperedSpectrumEquiv F r).symm x).outRep
/-- The representative `x.outRep` of a point in `TemperedSpectrum F r` is smooth. -/
theorem TemperedSpectrum.outRep_isSmooth [IsTopologicalRing F] {r : ℕ} (x : TemperedSpectrum F r) :
    x.outRep.IsSmooth := ((temperedSpectrumEquiv F r).symm x).outRep_isSmooth
/-- The representative `x.outRep` of a point in `TemperedSpectrum F r` is irreducible. -/
theorem TemperedSpectrum.outRep_isIrreducible [IsTopologicalRing F] {r : ℕ}
    (x : TemperedSpectrum F r) : x.outRep.IsIrreducible :=
  ((temperedSpectrumEquiv F r).symm x).outRep_isIrreducible
/-- The representative `x.outRep` of a point in `TemperedSpectrum F r` is tempered. -/
theorem TemperedSpectrum.outRep_isTempered [IsTopologicalRing F] {r : ℕ}
    (x : TemperedSpectrum F r) : IsTempered x.outRep :=
  ((temperedSpectrumEquiv F r).symm x).outRep_isTempered
end TemperedDualAPI

section TemperedWeilDeligne
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Canonical Weil-group norm scale character $\|\cdot\|_F : W_F \to \mathbb{C}^\times$. -/
noncomputable def weilScaleChar : ClassFieldTheory.WeilGroup F →* ℂˣ :=
  ClassFieldTheory.weilNormChar F
    (Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'))
lemma weilScaleChar_def :
    weilScaleChar F =
      ClassFieldTheory.weilNormChar F
        (Units.mk0 (Nat.card 𝓀[F] : ℂ) (Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne')) :=
  rfl

/-- Carrier of tempered $r$-dimensional Weil--Deligne representations on `Fin r → ℂ`. -/
abbrev TemperedWeilDeligneCarrier (r : ℕ) : Type u :=
  { p : Representation ℂ (ClassFieldTheory.WeilGroup F) (Fin r → ℂ) ×
        Module.End ℂ (Fin r → ℂ) //
    p.1.IsSmoothWeilDeligne (weilScaleChar F) p.2 ∧ IsUnitarySmooth p.1 }

/-- Isomorphism setoid on `TemperedWeilDeligneCarrier F r`. -/
def temperedWeilDeligneSetoid (r : ℕ) : Setoid (TemperedWeilDeligneCarrier F r) where
  r p₁ p₂ := ∃ e : p₁.1.1.Equiv p₂.1.1, e.toIntertwiningMap.IsWeilDeligneHom p₁.1.2 p₂.1.2
  iseqv :=
    ⟨fun p ↦ ⟨Representation.Equiv.refl p.1.1,
        Representation.IntertwiningMap.isWeilDeligneHom_id p.1.1 p.1.2⟩,
     fun ⟨e, he⟩ ↦ ⟨e.symm, e.symm_isWeilDeligneHom he⟩,
     fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁.trans e₂, h₂.comp h₁⟩⟩

/-- Isomorphism classes of tempered $r$-dimensional Weil--Deligne representations. -/
def TemperedWeilDeligneParam (r : ℕ) : Type u := Quotient (temperedWeilDeligneSetoid F r)

/-- Canonical linear equivalence `(Fin a → ℂ) × (Fin b → ℂ) ≃ₗ[ℂ] (Fin (a + b) → ℂ)`. -/
def prodFinLinearEquiv (a b : ℕ) : ((Fin a → ℂ) × (Fin b → ℂ)) ≃ₗ[ℂ] (Fin (a + b) → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℂ ℂ).symm.trans
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm)

/-- Transport a representation along a linear equivalence. -/
def repConjugate {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    Representation ℂ G W where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp
lemma repConjugate_def {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) (g : G) :
    repConjugate ρ e g = e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap) := rfl
@[simp, grind =] lemma repConjugate_apply {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) (g : G) (w : W) :
    repConjugate ρ e g w = e (ρ g (e.symm w)) := rfl

/-- Equivalence between `ρ` and `repConjugate ρ e`. -/
def repConjugateEquiv {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (e : V ≃ₗ[ℂ] W) :
    ρ.Equiv (repConjugate ρ e) where
  toLinearEquiv := e
  isIntertwining' g := LinearMap.ext fun v ↦ by simp [repConjugate]

/-- Direct sum of two unitarizable representations is unitarizable. -/
theorem isUnitarySmooth_prod {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (h₁ : IsUnitarySmooth ρ₁) (h₂ : IsUnitarySmooth ρ₂) : IsUnitarySmooth (ρ₁.prod ρ₂) := by
  obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
  have eq0 : ∀ {z : ℂ}, starRingEnd ℂ z = z → z.re = 0 → z = 0 := fun hconj hre ↦
    Complex.ext hre (by
      have him := congrArg Complex.im hconj; simp only [Complex.conj_im] at him
      rw [Complex.zero_im]; linarith)
  refine ⟨{
    inner := fun x y ↦ c₁.inner x.1 y.1 + c₂.inner x.2 y.2
    conj_inner_symm := fun x y ↦ by rw [map_add, c₁.conj_inner_symm, c₂.conj_inner_symm]
    re_inner_nonneg := fun x ↦ by
      change 0 ≤ (c₁.inner x.1 x.1 + c₂.inner x.2 x.2).re
      rw [Complex.add_re]; exact add_nonneg (c₁.re_inner_nonneg x.1) (c₂.re_inner_nonneg x.2)
    add_left := fun x y z ↦ by
      change c₁.inner (x.1 + y.1) z.1 + c₂.inner (x.2 + y.2) z.2 = _
      rw [c₁.add_left, c₂.add_left]; ring
    smul_left := fun x y r ↦ by
      change c₁.inner (r • x.1) y.1 + c₂.inner (r • x.2) y.2 = _
      rw [c₁.smul_left, c₂.smul_left]; ring
    definite := fun x hx ↦ by
      have hre : (c₁.inner x.1 x.1).re + (c₂.inner x.2 x.2).re = 0 := by
        simpa [Complex.add_re] using congrArg Complex.re hx
      have h1 : 0 ≤ (c₁.inner x.1 x.1).re := c₁.re_inner_nonneg x.1
      have h2 : 0 ≤ (c₂.inner x.2 x.2).re := c₂.re_inner_nonneg x.2
      exact Prod.ext (c₁.definite x.1 (eq0 (c₁.conj_inner_symm x.1 x.1) (by linarith)))
        (c₂.definite x.2 (eq0 (c₂.conj_inner_symm x.2 x.2) (by linarith))) },
    fun g x y ↦ by
      change c₁.inner (ρ₁ g x.1) (ρ₁ g y.1) + c₂.inner (ρ₂ g x.2) (ρ₂ g y.2) =
        c₁.inner x.1 y.1 + c₂.inner x.2 y.2
      rw [hc₁ g x.1 y.1, hc₂ g x.2 y.2]⟩

variable {F} in
/-- Direct sum $\phi_1 \oplus \phi_2$ of tempered Weil--Deligne parameters. -/
noncomputable def TemperedWeilDeligneParam.directSum {a b : ℕ}
    (φ₁ : TemperedWeilDeligneParam F a) (φ₂ : TemperedWeilDeligneParam F b) :
    TemperedWeilDeligneParam F (a + b) :=
  Quotient.liftOn₂ φ₁ φ₂
    (fun p₁ p₂ ↦
      let e := prodFinLinearEquiv a b
      let ρ := repConjugate (p₁.1.1.prod p₂.1.1) e
      let N : Module.End ℂ (Fin (a + b) → ℂ) :=
        e.toLinearMap.comp ((p₁.1.2.prodMap p₂.1.2).comp e.symm.toLinearMap)
      let heq := repConjugateEquiv (p₁.1.1.prod p₂.1.1) e
      have hwd_hom : heq.toIntertwiningMap.IsWeilDeligneHom (p₁.1.2.prodMap p₂.1.2) N :=
        Representation.IntertwiningMap.isWeilDeligneHom_iff.mpr <|
          LinearMap.ext fun v ↦ by simp [N, heq, repConjugateEquiv]
      have hsm_prod : (p₁.1.1.prod p₂.1.1).IsSmooth :=
        Representation.isSmooth_iff.mpr fun ⟨v₁, v₂⟩ ↦ by
          obtain ⟨U₁, hU₁⟩ := Representation.isSmooth_iff.mp p₁.2.1.isSmooth v₁
          obtain ⟨U₂, hU₂⟩ := Representation.isSmooth_iff.mp p₂.2.1.isSmooth v₂
          exact ⟨U₁ ⊓ U₂, fun g hg ↦ Prod.ext (hU₁ g hg.1) (hU₂ g hg.2)⟩
      have hwd : ρ.IsSmoothWeilDeligne (weilScaleChar F) N :=
        Representation.isSmoothWeilDeligne_iff.mpr ⟨hsm_prod.of_equiv heq,
          (heq.isWeilDeligne_iff hwd_hom).mp (Representation.isWeilDeligne_prod_iff.mpr
            ⟨p₁.2.1.isWeilDeligne, p₂.2.1.isWeilDeligne⟩)⟩
      Quotient.mk (temperedWeilDeligneSetoid F (a + b))
        ⟨(ρ, N), hwd, (isUnitarySmooth_congr heq).mp (isUnitarySmooth_prod p₁.2.2 p₂.2.2)⟩)
    fun p₁ p₂ q₁ q₂ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ Quotient.sound' <| by
      let e := prodFinLinearEquiv a b
      let eProd : (p₁.1.1.prod p₂.1.1).Equiv (q₁.1.1.prod q₂.1.1) :=
        { toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
          isIntertwining' g := LinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
            (Representation.IntertwiningMap.isIntertwining _ _ e₁.toIntertwiningMap g v₁)
            (Representation.IntertwiningMap.isIntertwining _ _ e₂.toIntertwiningMap g v₂) }
      let eTot := (repConjugateEquiv (p₁.1.1.prod p₂.1.1) e).symm.trans
        (eProd.trans (repConjugateEquiv (q₁.1.1.prod q₂.1.1) e))
      have heTot : ∀ x, eTot x = e (e₁ (e.symm x).1, e₂ (e.symm x).2) := fun _ ↦ rfl
      refine ⟨eTot, Representation.IntertwiningMap.isWeilDeligneHom_iff.mpr <|
        LinearMap.ext fun v ↦ ?_⟩
      change eTot (e (p₁.1.2 (e.symm v).1, p₂.1.2 (e.symm v).2)) =
        e (q₁.1.2 (e.symm (eTot v)).1, q₂.1.2 (e.symm (eTot v)).2)
      rw [heTot, heTot, e.symm_apply_apply, e.symm_apply_apply]
      exact congrArg e (Prod.ext (h₁.apply _) (h₂.apply _))
end TemperedWeilDeligne
end TemperedDualSmallAndWD

/-! ### Section 4: standard Lean axioms $\mathrm{GL}_1$ Base Cases and Segment Separation
Witness -/

section GL1BaseAndWitness

/-- Canonical group isomorphism $\mathrm{GL}_1(R) \simeq^* R^\times$. -/
def gl1MulEquivUnits (R : Type*) [CommRing R] : GL (Fin 1) R ≃* Rˣ where
  toFun g := ⟨g.val 0 0, g.inv 0 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun g.val_inv 0) 0,
    by simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun g.inv_val 0) 0⟩
  invFun u := ⟨Matrix.of fun _ _ ↦ (u : R), Matrix.of fun _ _ ↦ (u⁻¹ : Rˣ),
    by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply],
    by ext i j; simp [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.one_apply]⟩
  left_inv g := by apply Units.ext; ext i j; simp [Fin.eq_zero i, Fin.eq_zero j]
  right_inv _ := Units.ext rfl
  map_mul' g₁ g₂ := Units.ext <| by
    change (g₁.val * g₂.val) 0 0 = g₁.val 0 0 * g₂.val 0 0; simp [Matrix.mul_apply]

/-- For $r = 1$, the maximal upper-unipotent subgroup $N_1(R)$ is trivial. -/
theorem maxUnipotentSubgroup_one_eq_bot (R : Type*) [CommRing R] :
    AutomorphicForm.maxUnipotentSubgroup R 1 = ⊥ := by
  ext u
  rw [Subgroup.mem_bot, AutomorphicForm.maxUnipotentSubgroup_def,
    AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  constructor
  · intro hu; apply Units.ext; ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]; exact hu.1 0 0 rfl
  · rintro rfl
    refine ⟨fun _ _ _ ↦ rfl, fun i j hij ↦ ?_, fun _ _ _ ↦ rfl, fun i j hij ↦ ?_⟩ <;>
      simp [Fin.eq_zero i, Fin.eq_zero j] at hij

/-- Every one-dimensional character representation `charRep χ` is irreducible. -/
theorem isIrreducible_charRep {G : Type*} [Group G] (χ : G →* ℂ) : (charRep χ).IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation (charRep χ)) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have hmem : (1 : ℂ) ∈ (⊥ : Subrepresentation (charRep χ)).toSubmodule := h ▸ trivial
      simp at hmem⟩⟩
  refine ⟨fun S ↦ ?_⟩
  by_cases h0 : ∀ z ∈ S.toSubmodule, z = 0
  · left; refine Subrepresentation.toSubmodule_injective (Submodule.ext fun z ↦ ?_)
    exact ⟨fun hz ↦ by simp [h0 z hz], fun hz ↦ by
      have hzeq : z = 0 := by simpa using hz
      exact hzeq ▸ S.toSubmodule.zero_mem⟩
  · push Not at h0; obtain ⟨z, hzS, hz0⟩ := h0
    right; refine Subrepresentation.toSubmodule_injective (by
      ext w; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have h1 : (w * z⁻¹) • z = w := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz0]
      exact h1 ▸ S.toSubmodule.smul_mem (w * z⁻¹) hzS)

/-- Every smooth representation of $\mathrm{GL}_1(F)$ is supercuspidal (no proper parabolics). -/
theorem isSupercuspidal_gl1_of_isSmooth {F : Type u} [Field F] [TopologicalSpace F]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin 1) F) V}
    (hsm : π.IsSmooth) : IsSupercuspidal π :=
  ⟨hsm, fun _ _ ha hb hab ↦ by omega⟩

/-- For $\mathrm{GL}_1(R)$, the Whittaker space of `charRep χ` is linearly equivalent to
$\mathbb{C}$. -/
def whittakerSpaceCharRepGl1Equiv (R : Type*) [CommRing R] (ψ : AddChar R ℂ)
    (χ : GL (Fin 1) R →* ℂ) : WhittakerSpace ψ (charRep χ) ≃ₗ[ℂ] ℂ where
  toFun f := f 1
  invFun c :=
    { toLinearMap := c • LinearMap.id
      isIntertwining' u := LinearMap.ext fun z ↦ by
        have hmem : (u : GL (Fin 1) R) ∈ (⊥ : Subgroup (GL (Fin 1) R)) :=
          maxUnipotentSubgroup_one_eq_bot R ▸ u.2
        have hu : (u : GL (Fin 1) R) = 1 := Subgroup.mem_bot.mp hmem
        have hch : genericUnipotentChar R 1 ψ u = 1 := by
          have : u = 1 := Subtype.ext hu; rw [this, map_one]
        simp [hu, hch] }
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv f := Representation.IntertwiningMap.ext <| LinearMap.ext fun z ↦ by
    have := f.toLinearMap.map_smul z 1; simpa [smul_eq_mul, mul_comm] using this.symm
  right_inv c := by simp

/-- For $\mathrm{GL}_1(R)$, the Whittaker space of `charRep χ` is finite-dimensional over
$\mathbb{C}$. -/
theorem finite_whittakerSpace_charRep_gl1 (R : Type*) [CommRing R] (ψ : AddChar R ℂ)
    (χ : GL (Fin 1) R →* ℂ) : Module.Finite ℂ (WhittakerSpace ψ (charRep χ)) :=
  Module.Finite.equiv (whittakerSpaceCharRepGl1Equiv R ψ χ).symm

/-- For $\mathrm{GL}_1(R)$, every character representation has one-dimensional Whittaker space. -/
theorem finrank_whittakerSpace_charRep_gl1 (R : Type*) [CommRing R] (ψ : AddChar R ℂ)
    (χ : GL (Fin 1) R →* ℂ) : Module.finrank ℂ (WhittakerSpace ψ (charRep χ)) = 1 := by
  rw [(whittakerSpaceCharRepGl1Equiv R ψ χ).finrank_eq, Module.finrank_self]

/-- **`[Nontrivial]` separation witness for `IsZelevinskySegmentRep`**: for `d = 1, k = 1` and
the trivial character of $\mathrm{GL}_1(F)$, `charRep 1` is a length-1 Zelevinsky segment
representation while the two-dimensional trivial representation on `Fin 2 → ℂ` is not. -/
theorem exists_isZelevinskySegmentRep_and_not_gl1 (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    let σ₀ : GLRep F 1 := ⟨ULift.{u} ℂ, inferInstance, inferInstance,
      Representation.trivial ℂ (GL (Fin 1) F) (ULift.{u} ℂ)⟩
    IsZelevinskySegmentRep σ₀ 0 (charRep (1 : GL (Fin (1 * 1)) F →* ℂ)) ∧
      ¬ IsZelevinskySegmentRep σ₀ 0
        (Representation.trivial ℂ (GL (Fin (1 * 1)) F) (Fin 2 → ℂ)) := by
  intro σ₀
  constructor
  · have hsm_triv : (charRep (1 : GL (Fin (1 * 1)) F →* ℂ)).IsSmooth :=
      Representation.isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ by simp⟩
    refine ⟨hsm_triv, isIrreducible_charRep 1, ?_⟩
    let f : Representation.IntertwiningMap
        ((iterParabolicInd (segmentInducedList σ₀ 0 1)).cast
          (totalDeg_segmentInducedList σ₀ 0 1)).rep (charRep (1 : GL (Fin (1 * 1)) F →* ℂ)) :=
      { toLinearMap := { toFun x := x.down, map_add' _ _ := rfl, map_smul' _ _ := rfl }
        isIntertwining' g := LinearMap.ext fun x ↦ by
          change (nuTwist (0 + ((0 : ℕ) : ℂ)) σ₀.rep
            (glCastEquiv (totalDeg_segmentInducedList σ₀ 0 1).symm g) x).down =
            charRep (1 : GL (Fin (1 * 1)) F →* ℂ) g x.down
          simp [σ₀]; rfl }
    exact ⟨f, fun z ↦ ⟨ULift.up z, rfl⟩⟩
  · intro hseg
    have hirr := hseg.2.1
    let S : Subrepresentation (Representation.trivial ℂ (GL (Fin (1 * 1)) F) (Fin 2 → ℂ)) :=
      ⟨Submodule.span ℂ {fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0}, fun _ _ hv ↦ by
        simpa using hv⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top S with hbot | htop
    · have hmem : (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) ∈ S.toSubmodule :=
        Submodule.subset_span (Set.mem_singleton _)
      rw [hbot] at hmem
      have h0 : (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) = 0 := by simpa using hmem
      exact one_ne_zero (congrFun h0 0)
    · have hmem : (fun i : Fin 2 ↦ if i = 1 then (1 : ℂ) else 0) ∈ S.toSubmodule := by
        rw [htop]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1

end GL1BaseAndWitness

end PadicGL
