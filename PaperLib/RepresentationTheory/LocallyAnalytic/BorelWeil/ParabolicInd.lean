module

public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Action
public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Submodule
public import PaperLib.RepresentationTheory.LocallyAnalytic.AlgebraicWeight.Weight
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.Admissible
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.OppositeBorel
public import PaperLib.RepresentationTheory.LocallyAnalytic.Defs.PartiallyAnalytic
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Topology.LocallyConstant.Basic

import TauCeti.RepresentationTheory.Coinduced

/-!
# Algebraic and Locally Constant Parabolic Induction for $\mathrm{GL}_2$

This module equips multi-embedding algebraic weight representations $\mathrm{alg}(h_S)$ with their
canonical partially locally analytic structure and develops algebraic and locally constant
parabolic induction together with $\mathrm{GL}_2(K)$ Borel specializations:

1. **Partially locally analytic structure on $\mathrm{alg}(h_S)$**:
   `Representation.algWeightPartiallyAnalytic` packages `Representation.algWeightRep` and
   `Representation.algWeightLieHom` via the principal filtration supported on `S`, proving local
   `S`-analyticity (`Representation.isLocallyAnalyticAt_algWeightPartiallyAnalytic`).
2. **Algebraic and locally constant parabolic induction**:
   `Representation.algParabolicInd` ($I^{\mathrm{alg}}_P(\chi)$) and
   `Representation.locConstParabolicInd` ($I^{\mathrm{sm}}_P(\chi)$, requiring no topology on `E`),
   their underlying submodules, and the canonical intertwining inclusion
   `Representation.locConstParabolicIndIncl`.
3. **Upper and opposite Borel specializations on $\mathrm{GL}_2(K)$**:
   `Representation.gl2BorelAlgInd`, `Representation.oppBorelAlgInd`,
   `Representation.gl2BorelLocConstInd`, and `Representation.oppBorelLocConstInd`.

## Main declarations

* `Representation.algWeightPartiallyAnalytic`,
  `Representation.isLocallyAnalyticAt_algWeightPartiallyAnalytic`
* `Representation.algParabolicIndSubmodule`, `Representation.algParabolicInd`,
  `Representation.locConstParabolicIndSubmodule`, `Representation.locConstParabolicInd`,
  `Representation.locConstParabolicIndIncl`
* `Representation.gl2BorelAlgInd`, `Representation.oppBorelAlgInd`,
  `Representation.gl2BorelLocConstInd`, `Representation.oppBorelLocConstInd`
-/

public section

namespace Representation

/-! ### Partially locally analytic structure on multi-embedding algebraic weight modules -/

section AlgWeightPartiallyAnalytic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι K E : Type*} [DecidableEq ι] [CommRing K] [CommRing E]

/-- The multi-embedding algebraic weight module $\mathrm{alg}(h_S)$ equipped with its
$\mathrm{GL}_2(K)$-representation, directional $\mathfrak{gl}_2(E)$-actions, and principal
analyticity filtration supported on $S$. -/
noncomputable def algWeightPartiallyAnalytic (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    PartiallyAnalytic E (GL (Fin 2) K) (Matrix (Fin 2) (Fin 2) E) ι
      (algWeightSubmodule E (↑S : Set ι) h) :=
  PartiallyAnalytic.ofSupported (algWeightRep emb S h) (algWeightLieHom E S h) (↑S : Set ι)
    (fun hne X Y ↦ algWeightLieHom_comm E S h hne X Y)
    (fun hσ ↦ algWeightLieHom_of_notMem E h (Finset.mem_coe.not.mp hσ))

theorem algWeightPartiallyAnalytic_def (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    algWeightPartiallyAnalytic emb S h =
      PartiallyAnalytic.ofSupported (algWeightRep emb S h) (algWeightLieHom E S h) (↑S : Set ι)
        (fun hne X Y ↦ algWeightLieHom_comm E S h hne X Y)
        (fun hσ ↦ algWeightLieHom_of_notMem E h (Finset.mem_coe.not.mp hσ)) := by
  rfl

@[simp, grind =]
theorem algWeightPartiallyAnalytic_rep (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    (algWeightPartiallyAnalytic emb S h).rep = algWeightRep emb S h := by
  rw [algWeightPartiallyAnalytic_def, PartiallyAnalytic.ofSupported_rep]

@[simp, grind =]
theorem algWeightPartiallyAnalytic_lieAct (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    (algWeightPartiallyAnalytic emb S h).lieAct = algWeightLieHom E S h := by
  rw [algWeightPartiallyAnalytic_def, PartiallyAnalytic.ofSupported_lieAct]

@[simp, grind =]
theorem algWeightPartiallyAnalytic_anSubmodule_of_subset (emb : ι → (K →+* E)) {S : Finset ι}
    {J : Set ι} (h : (ι → ℤ) × (ι → ℤ)) (hJ : (↑S : Set ι) ⊆ J) :
    (algWeightPartiallyAnalytic emb S h).anSubmodule J = ⊤ := by
  rw [algWeightPartiallyAnalytic_def]
  exact PartiallyAnalytic.ofSupported_anSubmodule_of_subset _ _ _ _ hJ

@[simp, grind =]
theorem algWeightPartiallyAnalytic_anSubmodule_of_not_subset (emb : ι → (K →+* E)) {S : Finset ι}
    {J : Set ι} (h : (ι → ℤ) × (ι → ℤ)) (hJ : ¬ (↑S : Set ι) ⊆ J) :
    (algWeightPartiallyAnalytic emb S h).anSubmodule J = ⊥ := by
  rw [algWeightPartiallyAnalytic_def]
  exact PartiallyAnalytic.ofSupported_anSubmodule_of_not_subset _ _ _ _ hJ

/-- Equipped with the principal filtration $\mathcal{F}_S$, the multi-embedding algebraic weight
module $\mathrm{alg}(h_S)$ is locally $S$-analytic. -/
theorem isLocallyAnalyticAt_algWeightPartiallyAnalytic (emb : ι → (K →+* E)) (S : Finset ι)
    (h : (ι → ℤ) × (ι → ℤ)) :
    (algWeightPartiallyAnalytic emb S h).IsLocallyAnalyticAt (↑S : Set ι) := by
  rw [algWeightPartiallyAnalytic_def]
  exact PartiallyAnalytic.isLocallyAnalyticAt_ofSupported _ _ _ _ _

end AlgWeightPartiallyAnalytic

/-! ### Algebraic and locally constant parabolic induction -/

section AlgParabolicInd

variable {E G M : Type*} [CommRing E] [Group G] [Group M]

/-- Underlying $E$-submodule $I^{\mathrm{alg}}_P(\chi) \le (G \to E)$ of algebraic parabolic
coinduction from a subgroup $P \le G$ along $\pi : P \to M$ and $\chi : M \to E^\times$. -/
@[expose] def algParabolicIndSubmodule (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    Submodule E (G → E) :=
  coindV P.subtype ((ofLinearCharacter χ).comp π)

theorem algParabolicIndSubmodule_def (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    algParabolicIndSubmodule P π χ = coindV P.subtype ((ofLinearCharacter χ).comp π) := by
  rfl

@[simp, grind =]
theorem mem_algParabolicIndSubmodule_iff {P : Subgroup G} {π : P →* M} {χ : M →* Eˣ} {f : G → E} :
    f ∈ algParabolicIndSubmodule P π χ ↔
      ∀ (p : P) (g : G), f ((p : G) * g) = (χ (π p) : E) * f g := by
  rw [algParabolicIndSubmodule_def, mem_coindV]
  simp only [Subgroup.coe_subtype, MonoidHom.comp_apply, ofLinearCharacter_apply]

/-- Algebraic parabolic coinduction $I^{\mathrm{alg}}_P(\chi)$, acting by right translation
$(h \cdot f)(g) = f(g h)$ on `algParabolicIndSubmodule P π χ`. -/
@[expose] def algParabolicInd (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    Representation E G (algParabolicIndSubmodule P π χ) :=
  coind P.subtype ((ofLinearCharacter χ).comp π)

theorem algParabolicInd_def (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    algParabolicInd P π χ = coind P.subtype ((ofLinearCharacter χ).comp π) := by
  rfl

@[simp, grind =]
theorem coe_algParabolicInd_apply (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ)
    (h : G) (f : algParabolicIndSubmodule P π χ) (g : G) :
    (algParabolicInd P π χ h f : G → E) g = (f : G → E) (g * h) := by
  rfl

end AlgParabolicInd

section LocConstParabolicIndSubmodule

variable {E G M : Type*} [CommRing E] [Group G] [TopologicalSpace G] [Group M]

/-- Underlying $E$-submodule $I^{\mathrm{sm}}_P(\chi) \le (G \to E)$ of smooth (locally constant)
parabolic induction, consisting of locally constant functions $f : G \to E$ satisfying
$f(p g) = \chi(\pi(p)) f(g)$. -/
def locConstParabolicIndSubmodule (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    Submodule E (G → E) where
  carrier := {f : G → E |
    (∀ (p : P) (g : G), f ((p : G) * g) = (χ (π p) : E) * f g) ∧ IsLocallyConstant f}
  zero_mem' := ⟨fun _ _ ↦ by simp, IsLocallyConstant.const 0⟩
  add_mem' {f₁ f₂} := by
    rintro ⟨hL₁, hc₁⟩ ⟨hL₂, hc₂⟩
    refine ⟨fun p g ↦ ?_, hc₁.add hc₂⟩
    simp only [Pi.add_apply, hL₁ p g, hL₂ p g, mul_add]
  smul_mem' c {f} := by
    rintro ⟨hL, hc⟩
    refine ⟨fun p g ↦ ?_, hc.comp (c • ·)⟩
    simp only [Pi.smul_apply, smul_eq_mul, hL p g]
    ring

theorem locConstParabolicIndSubmodule_def (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    (locConstParabolicIndSubmodule P π χ : Set (G → E)) =
      {f : G → E |
        (∀ (p : P) (g : G), f ((p : G) * g) = (χ (π p) : E) * f g) ∧ IsLocallyConstant f} := by
  rfl

@[simp, grind =]
theorem mem_locConstParabolicIndSubmodule_iff {P : Subgroup G} {π : P →* M} {χ : M →* Eˣ}
    {f : G → E} :
    f ∈ locConstParabolicIndSubmodule P π χ ↔
      (∀ (p : P) (g : G), f ((p : G) * g) = (χ (π p) : E) * f g) ∧ IsLocallyConstant f :=
  Iff.rfl

/-- The smooth (locally constant) parabolic induction submodule $I^{\mathrm{sm}}_P(\chi)$ is
contained in the algebraic parabolic induction submodule $I^{\mathrm{alg}}_P(\chi)$. -/
theorem locConstParabolicIndSubmodule_le_algParabolicIndSubmodule
    (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    locConstParabolicIndSubmodule P π χ ≤ algParabolicIndSubmodule P π χ :=
  fun _ hf ↦ mem_algParabolicIndSubmodule_iff.mpr hf.1

end LocConstParabolicIndSubmodule

section LocConstParabolicInd

variable {E G M : Type*} [CommRing E] [Group G] [TopologicalSpace G] [ContinuousMul G] [Group M]

/-- Smooth (locally constant) parabolic induction $I^{\mathrm{sm}}_P(\chi)$ of a character
$\chi : M \to E^\times$, acting by right translation $(h \cdot f)(g) = f(g h)$. -/
def locConstParabolicInd (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    Representation E G (locConstParabolicIndSubmodule P π χ) where
  toFun h :=
    { toFun f := ⟨fun g ↦ (f : G → E) (g * h),
        ⟨fun p g ↦ by
          change (f : G → E) ((p : G) * g * h) = (χ (π p) : E) * (f : G → E) (g * h)
          rw [mul_assoc, f.2.1 p (g * h)],
          f.2.2.comp_continuous (continuous_mul_const h)⟩⟩
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl }
  map_one' := by ext f g; change (f : G → E) (g * 1) = (f : G → E) g; rw [mul_one]
  map_mul' h₁ h₂ := by
    ext f g; change (f : G → E) (g * (h₁ * h₂)) = (f : G → E) (g * h₁ * h₂); rw [mul_assoc]

theorem locConstParabolicInd_def (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ)
    (h : G) (f : locConstParabolicIndSubmodule P π χ) :
    (locConstParabolicInd P π χ h f : G → E) = fun g ↦ (f : G → E) (g * h) := by
  rfl

@[simp, grind =]
theorem coe_locConstParabolicInd_apply (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ)
    (h : G) (f : locConstParabolicIndSubmodule P π χ) (g : G) :
    (locConstParabolicInd P π χ h f : G → E) g = (f : G → E) (g * h) := by
  rfl

/-- Canonical $G$-intertwining inclusion $I^{\mathrm{sm}}_P(\chi) \hookrightarrow
I^{\mathrm{alg}}_P(\chi)$. -/
def locConstParabolicIndIncl (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    (locConstParabolicInd P π χ).IntertwiningMap (algParabolicInd P π χ) where
  toLinearMap :=
    Submodule.inclusion (locConstParabolicIndSubmodule_le_algParabolicIndSubmodule P π χ)
  isIntertwining' _ := rfl

theorem locConstParabolicIndIncl_def (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    (locConstParabolicIndIncl P π χ).toLinearMap =
      Submodule.inclusion (locConstParabolicIndSubmodule_le_algParabolicIndSubmodule P π χ) := by
  rfl

@[simp, grind =]
theorem coe_locConstParabolicIndIncl_apply (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ)
    (f : locConstParabolicIndSubmodule P π χ) :
    (locConstParabolicIndIncl P π χ f : G → E) = (f : G → E) := by
  rfl

/-- The canonical inclusion $I^{\mathrm{sm}}_P(\chi) \hookrightarrow I^{\mathrm{alg}}_P(\chi)$
is injective. -/
theorem locConstParabolicIndIncl_injective (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ) :
    Function.Injective (locConstParabolicIndIncl P π χ) := by
  intro f₁ f₂ h
  apply Subtype.ext
  simpa only [coe_locConstParabolicIndIncl_apply] using congrArg Subtype.val h

end LocConstParabolicInd

/-! ### $\mathrm{GL}_2(K)$ Borel specializations -/

section GL2BorelInd

variable {E : Type*} [CommRing E] (K : Type*) [CommRing K]

/-- Algebraic parabolic coinduction $I^{\mathrm{alg}}_B(\chi)$ from the upper Borel subgroup
$B(K) \le \mathrm{GL}_2(K)$ along $\pi_B$. -/
@[expose] def gl2BorelAlgInd (χ : Kˣ × Kˣ →* Eˣ) :
    Representation E (GL (Fin 2) K)
      (algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ) :=
  algParabolicInd (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ

theorem gl2BorelAlgInd_def (χ : Kˣ × Kˣ →* Eˣ) :
    gl2BorelAlgInd K χ = algParabolicInd (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ := by
  rfl

@[simp, grind =]
theorem coe_gl2BorelAlgInd_apply (χ : Kˣ × Kˣ →* Eˣ) (h : GL (Fin 2) K)
    (f : algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ)
    (g : GL (Fin 2) K) :
    (gl2BorelAlgInd K χ h f : GL (Fin 2) K → E) g = (f : GL (Fin 2) K → E) (g * h) := by
  rfl

/-- Algebraic parabolic coinduction $I^{\mathrm{alg}}_{\overline{B}}(\chi)$ from the opposite Borel
subgroup $\overline{B}(K) \le \mathrm{GL}_2(K)$ along $\pi_{\overline{B}}$. -/
@[expose] def oppBorelAlgInd (χ : Kˣ × Kˣ →* Eˣ) :
    Representation E (GL (Fin 2) K)
      (algParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
        Matrix.GeneralLinearGroup.oppBorelDiag χ) :=
  algParabolicInd (Matrix.GeneralLinearGroup.oppBorel K) Matrix.GeneralLinearGroup.oppBorelDiag χ

theorem oppBorelAlgInd_def (χ : Kˣ × Kˣ →* Eˣ) :
    oppBorelAlgInd K χ =
      algParabolicInd (Matrix.GeneralLinearGroup.oppBorel K)
        Matrix.GeneralLinearGroup.oppBorelDiag χ := by
  rfl

@[simp, grind =]
theorem coe_oppBorelAlgInd_apply (χ : Kˣ × Kˣ →* Eˣ) (h : GL (Fin 2) K)
    (f : algParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
      Matrix.GeneralLinearGroup.oppBorelDiag χ)
    (g : GL (Fin 2) K) :
    (oppBorelAlgInd K χ h f : GL (Fin 2) K → E) g = (f : GL (Fin 2) K → E) (g * h) := by
  rfl

/-- Smooth (locally constant) parabolic induction $I^{\mathrm{sm}}_B(\chi)$ from the upper Borel
subgroup $B(K) \le \mathrm{GL}_2(K)$ when $\mathrm{GL}_2(K)$ has continuous multiplication. -/
def gl2BorelLocConstInd [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]
    (χ : Kˣ × Kˣ →* Eˣ) :
    Representation E (GL (Fin 2) K)
      (locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ) :=
  locConstParabolicInd (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ

theorem gl2BorelLocConstInd_def [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]
    (χ : Kˣ × Kˣ →* Eˣ) :
    gl2BorelLocConstInd K χ =
      locConstParabolicInd (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ := by
  rfl

@[simp, grind =]
theorem coe_gl2BorelLocConstInd_apply [TopologicalSpace (GL (Fin 2) K)]
    [ContinuousMul (GL (Fin 2) K)] (χ : Kˣ × Kˣ →* Eˣ) (h : GL (Fin 2) K)
    (f : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag χ)
    (g : GL (Fin 2) K) :
    (gl2BorelLocConstInd K χ h f : GL (Fin 2) K → E) g = (f : GL (Fin 2) K → E) (g * h) := by
  rfl

/-- Smooth (locally constant) parabolic induction $I^{\mathrm{sm}}_{\overline{B}}(\chi)$ from the
opposite Borel subgroup $\overline{B}(K) \le \mathrm{GL}_2(K)$ when $\mathrm{GL}_2(K)$ has
continuous multiplication. -/
def oppBorelLocConstInd [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]
    (χ : Kˣ × Kˣ →* Eˣ) :
    Representation E (GL (Fin 2) K)
      (locConstParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
        Matrix.GeneralLinearGroup.oppBorelDiag χ) :=
  locConstParabolicInd (Matrix.GeneralLinearGroup.oppBorel K)
    Matrix.GeneralLinearGroup.oppBorelDiag χ

theorem oppBorelLocConstInd_def [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]
    (χ : Kˣ × Kˣ →* Eˣ) :
    oppBorelLocConstInd K χ =
      locConstParabolicInd (Matrix.GeneralLinearGroup.oppBorel K)
        Matrix.GeneralLinearGroup.oppBorelDiag χ := by
  rfl

@[simp, grind =]
theorem coe_oppBorelLocConstInd_apply [TopologicalSpace (GL (Fin 2) K)]
    [ContinuousMul (GL (Fin 2) K)] (χ : Kˣ × Kˣ →* Eˣ) (h : GL (Fin 2) K)
    (f : locConstParabolicIndSubmodule (Matrix.GeneralLinearGroup.oppBorel K)
      Matrix.GeneralLinearGroup.oppBorelDiag χ)
    (g : GL (Fin 2) K) :
    (oppBorelLocConstInd K χ h f : GL (Fin 2) K → E) g = (f : GL (Fin 2) K → E) (g * h) := by
  rfl

end GL2BorelInd

end Representation
