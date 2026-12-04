module

public import PaperLib.RepresentationTheory.LocallyAnalytic.BorelWeil.Frobenius
public import PaperLib.RepresentationTheory.LocallyAnalytic.BorelWeil.Injectivity
public import PaperLib.RepresentationTheory.LocallyAnalytic.BorelWeil.ParabolicInd

/-!
# Smooth and Locally Analytic Steinberg Quotients and Companion Submodule Sums

This module constructs smooth and locally analytic Steinberg representations of $\mathrm{GL}_2(K)$,
proves the universal Steinberg quotient descent criterion into representation quotients modulo
twisted algebraic weight submodules, establishes companion submodule sum quotients for locally
$S$-analytic partially locally analytic representations, and proves nontriviality of both discrete
and level-$2$ congruence Steinberg quotients over every nontrivial commutative ring $E$:

1. **Constant submodules and smooth/locally analytic Steinberg quotients**:
   - `Representation.algParabolicConstSubmodule` ($E \cdot \mathbf{1} \le I^{\mathrm{alg}}_P(1)$)
     and `Representation.locConstParabolicConstSubmodule`
     ($E \cdot \mathbf{1} \le I^{\mathrm{sm}}_P(1)$) for any subgroup $P \le G$ and homomorphism
     $\pi : P \to M$.
   - `Representation.gl2SmoothSteinbergRep` ($\mathrm{St}^{\mathrm{sm}}_E =
     I^{\mathrm{sm}}_B(1) / (E \cdot \mathbf{1})$), `Representation.twistedSmoothSteinbergRep`
     ($\mathrm{St}(\alpha) = (\alpha \circ \det) \otimes_E \mathrm{St}^{\mathrm{sm}}_E$), and
     `Representation.locallyAnalyticSteinbergRep` ($\mathrm{St}(\alpha, h_S) =
     \mathrm{St}(\alpha) \otimes_E \mathrm{alg}(h_S)$), together with the canonical surjective
     $\mathrm{GL}_2(K)$-intertwining quotient map `Representation.locallyAnalyticSteinbergQuotMap`
     from $I^{\mathrm{sm}}_B(1) \otimes_E F(\alpha, h_S)$ to $\mathrm{St}(\alpha, h_S)$.
2. **Steinberg quotient descent and injectivity criterion**:
   - `Representation.locallyAnalyticSteinbergDesc`,
     `Representation.existsUnique_locallyAnalyticSteinbergIntertwiningMap`, and
     `Representation.locallyAnalyticSteinbergDesc_injective_iff` prove existence, uniqueness, and
     the exact injectivity criterion $\mu_{\mathrm{sm}}^{-1}(\mathrm{im}\,\iota_F) \subseteq
     \ker q_{\mathrm{St}}$ for descending $\mu_{\mathrm{sm}} : I^{\mathrm{sm}}_B(1) \otimes_E
     F(\alpha, h_S) \to W$ to
     $\overline{\mu} : \mathrm{St}(\alpha, h_S) \to W / \mathrm{im}(\iota_F)$.
3. **Companion direct-sum images and locally $S$-analytic quotients**:
   - `Representation.range_directSumToModule_eq_iSup` identifies the image of
     $\bigoplus_{\tau \in S} \theta_\tau : \bigoplus_{\tau \in S} I_\tau \to I$ with
     $\bigsqcup_{\tau \in S} \mathrm{im}(\theta_\tau)$, and
     `Representation.PartiallyAnalytic.companionSumQuotient` equips
     $I / \bigsqcup_{\tau \in S} \mathrm{im}(\theta_\tau)$ with its canonical locally $S$-analytic
     partially locally analytic structure (`isLocallyAnalyticAt_companionSumQuotient`).
4. **Discrete and level-$2$ congruence nontriviality**:
   - `Representation.nontrivial_gl2SmoothSteinberg_of_discrete` proves nontriviality of
     $\mathrm{St}^{\mathrm{sm}}_E$ for discrete $\mathrm{GL}_2(K)$ over nontrivial $K$ and $E$.
   - `Matrix.GeneralLinearGroup.modTwoCongruenceTopology` equips $\mathrm{GL}_2(\mathbb{Z})$ with
     the level-$2$ congruence topology pulled back from discrete
     $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$, and
     `Representation.nontrivial_gl2BorelAlgSteinberg_int` and
     `Representation.nontrivial_gl2BorelAlgModLocConst_int_modTwo` prove nontriviality of both
     $I^{\mathrm{alg}}_B(1) / (E \cdot \mathbf{1})$ and
     $I^{\mathrm{alg}}_B(1) / I^{\mathrm{sm}}_B(1)$.

## Main declarations

* `Representation.algParabolicConstLinearMap`, `Representation.algParabolicConstSubmodule`,
  `Representation.locConstParabolicConstLinearMap`, `Representation.locConstParabolicConstSubmodule`
* `Representation.gl2SmoothSteinbergCarrier`, `Representation.gl2SmoothSteinbergRep`,
  `Representation.gl2SmoothSteinbergMk`, `Representation.twistedSmoothSteinbergRep`,
  `Representation.locallyAnalyticSteinbergRep`, `Representation.locallyAnalyticSteinbergTprodEquiv`,
  `Representation.locallyAnalyticSteinbergConstInl`,
  `Representation.locallyAnalyticSteinbergQuotMap`
* `Representation.locallyAnalyticSteinbergDesc`,
  `Representation.existsUnique_locallyAnalyticSteinbergIntertwiningMap`,
  `Representation.locallyAnalyticSteinbergDesc_injective_iff`
* `Representation.range_directSumToModule_eq_iSup`,
  `Representation.PartiallyAnalytic.companionSumQuotient`,
  `Representation.PartiallyAnalytic.isLocallyAnalyticAt_companionSumQuotient`
* `Representation.nontrivial_gl2SmoothSteinberg_of_discrete`,
  `Matrix.GeneralLinearGroup.modTwoCongruenceTopology`,
  `Matrix.GeneralLinearGroup.isTopologicalGroup_modTwoCongruenceTopology`,
  `Representation.nontrivial_gl2BorelAlgSteinberg_int`,
  `Representation.nontrivial_gl2BorelAlgModLocConst_int_modTwo`
-/

open scoped TensorProduct
open DirectSum

public section

namespace Representation

/-! ### Constant submodules of algebraic and smooth parabolic induction -/

section ConstantSubmodule

variable (E : Type*) [CommRing E] {G M : Type*} [Group G] [Group M]

/-- Constant-function $E$-linear embedding $E \to I^{\mathrm{alg}}_P(1)$ sending $c \in E$ to the
constant function $g \mapsto c$. -/
def algParabolicConstLinearMap (P : Subgroup G) (π : P →* M) :
    E →ₗ[E] algParabolicIndSubmodule P π (1 : M →* Eˣ) where
  toFun c := ⟨fun _ ↦ c, mem_algParabolicIndSubmodule_iff.mpr fun _ _ ↦ by simp⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem algParabolicConstLinearMap_def (P : Subgroup G) (π : P →* M) (c : E) :
    (algParabolicConstLinearMap E P π c : G → E) = fun _ ↦ c := by
  rw [algParabolicConstLinearMap]; rfl

@[simp, grind =]
theorem coe_algParabolicConstLinearMap_apply (P : Subgroup G) (π : P →* M) (c : E) (g : G) :
    (algParabolicConstLinearMap E P π c : G → E) g = c := by
  rw [algParabolicConstLinearMap_def]

/-- The $G$-invariant $E$-submodule $E \cdot \mathbf{1} \le I^{\mathrm{alg}}_P(1)$ of constant
functions on $G$. -/
def algParabolicConstSubmodule (P : Subgroup G) (π : P →* M) :
    Submodule E (algParabolicIndSubmodule P π (1 : M →* Eˣ)) :=
  LinearMap.range (algParabolicConstLinearMap E P π)

theorem algParabolicConstSubmodule_def (P : Subgroup G) (π : P →* M) :
    algParabolicConstSubmodule E P π = LinearMap.range (algParabolicConstLinearMap E P π) := by
  rw [algParabolicConstSubmodule]

@[simp, grind =]
theorem mem_algParabolicConstSubmodule_iff {P : Subgroup G} {π : P →* M}
    {f : algParabolicIndSubmodule P π (1 : M →* Eˣ)} :
    f ∈ algParabolicConstSubmodule E P π ↔ ∃ c : E, ∀ g : G, (f : G → E) g = c := by
  rw [algParabolicConstSubmodule_def, LinearMap.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun g ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext (funext fun g ↦ ?_)⟩⟩
  · rw [← hc, coe_algParabolicConstLinearMap_apply]
  · rw [coe_algParabolicConstLinearMap_apply, hc g]

/-- $G$-invariance of the constant submodule $E \cdot \mathbf{1} \le I^{\mathrm{alg}}_P(1)$ under
right translation. -/
theorem le_comap_algParabolicConstSubmodule (P : Subgroup G) (π : P →* M) (h : G) :
    algParabolicConstSubmodule E P π ≤
      (algParabolicConstSubmodule E P π).comap (algParabolicInd P π 1 h) := by
  intro f hf
  rcases (mem_algParabolicConstSubmodule_iff E).mp hf with ⟨c, hc⟩
  rw [Submodule.mem_comap, mem_algParabolicConstSubmodule_iff E]
  exact ⟨c, fun g ↦ hc (g * h)⟩

variable [TopologicalSpace G]

/-- Constant-function $E$-linear embedding $E \to I^{\mathrm{sm}}_P(1)$ sending $c \in E$ to the
constant locally constant function $g \mapsto c$. -/
def locConstParabolicConstLinearMap (P : Subgroup G) (π : P →* M) :
    E →ₗ[E] locConstParabolicIndSubmodule P π (1 : M →* Eˣ) where
  toFun c := ⟨fun _ ↦ c,
    mem_locConstParabolicIndSubmodule_iff.mpr ⟨fun _ _ ↦ by simp, IsLocallyConstant.const c⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem locConstParabolicConstLinearMap_def (P : Subgroup G) (π : P →* M) (c : E) :
    (locConstParabolicConstLinearMap E P π c : G → E) = fun _ ↦ c := by
  rw [locConstParabolicConstLinearMap]; rfl

@[simp, grind =]
theorem coe_locConstParabolicConstLinearMap_apply (P : Subgroup G) (π : P →* M) (c : E) (g : G) :
    (locConstParabolicConstLinearMap E P π c : G → E) g = c := by
  rw [locConstParabolicConstLinearMap_def]

/-- The constant-function $E$-submodule $E \cdot \mathbf{1} \le I^{\mathrm{sm}}_P(1)$ inside
trivial-character smooth parabolic induction. -/
def locConstParabolicConstSubmodule (P : Subgroup G) (π : P →* M) :
    Submodule E (locConstParabolicIndSubmodule P π (1 : M →* Eˣ)) :=
  LinearMap.range (locConstParabolicConstLinearMap E P π)

theorem locConstParabolicConstSubmodule_def (P : Subgroup G) (π : P →* M) :
    locConstParabolicConstSubmodule E P π =
      LinearMap.range (locConstParabolicConstLinearMap E P π) := by
  rw [locConstParabolicConstSubmodule]

@[simp, grind =]
theorem mem_locConstParabolicConstSubmodule_iff {P : Subgroup G} {π : P →* M}
    {f : locConstParabolicIndSubmodule P π (1 : M →* Eˣ)} :
    f ∈ locConstParabolicConstSubmodule E P π ↔ ∃ c : E, ∀ g : G, (f : G → E) g = c := by
  rw [locConstParabolicConstSubmodule_def, LinearMap.mem_range]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun g ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext (funext fun g ↦ ?_)⟩⟩
  · rw [← hc, coe_locConstParabolicConstLinearMap_apply]
  · rw [coe_locConstParabolicConstLinearMap_apply, hc g]

/-- $G$-invariance of the constant submodule $E \cdot \mathbf{1} \le I^{\mathrm{sm}}_P(1)$ under
right translation. -/
theorem le_comap_locConstParabolicConstSubmodule [ContinuousMul G] (P : Subgroup G) (π : P →* M)
    (h : G) :
    locConstParabolicConstSubmodule E P π ≤
      (locConstParabolicConstSubmodule E P π).comap (locConstParabolicInd P π 1 h) := by
  intro f hf
  rcases (mem_locConstParabolicConstSubmodule_iff E).mp hf with ⟨c, hc⟩
  rw [Submodule.mem_comap, mem_locConstParabolicConstSubmodule_iff E]
  refine ⟨c, fun g ↦ ?_⟩
  rw [coe_locConstParabolicInd_apply, hc (g * h)]

end ConstantSubmodule

/-! ### Smooth and locally analytic Steinberg representations of $\mathrm{GL}_2(K)$ -/

section SmoothSteinbergCarrier

variable (K E : Type*) [CommRing K] [CommRing E] [TopologicalSpace (GL (Fin 2) K)]

/-- Underlying $E$-module carrier $I^{\mathrm{sm}}_B(1) / (E \cdot \mathbf{1})$ of the smooth
Steinberg representation of $\mathrm{GL}_2(K)$. -/
abbrev gl2SmoothSteinbergCarrier : Type _ :=
  locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag (1 : Kˣ × Kˣ →* Eˣ) ⧸
    locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag

end SmoothSteinbergCarrier

section SteinbergDefs

variable (K E : Type*) [CommRing K] [CommRing E]
  [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]

/-- $\mathrm{GL}_2(K)$-invariance of the constant submodule $E \cdot \mathbf{1} \le
I^{\mathrm{sm}}_B(1)$ under right translation. -/
lemma le_comap_gl2BorelLocConstConstSubmodule (h : GL (Fin 2) K) :
    locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag ≤
      (locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag).comap
        (gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ) h) := by
  rw [gl2BorelLocConstInd_def]
  exact le_comap_locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag h

/-- The **smooth Steinberg representation** $\mathrm{St}^{\mathrm{sm}}_E =
I^{\mathrm{sm}}_B(1) / (E \cdot \mathbf{1})$ of $\mathrm{GL}_2(K)$ over $E$. -/
noncomputable def gl2SmoothSteinbergRep :
    Representation E (GL (Fin 2) K) (gl2SmoothSteinbergCarrier K E) :=
  (gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).quotient
    (locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag)
    (le_comap_gl2BorelLocConstConstSubmodule K E)

variable {K E}

theorem gl2SmoothSteinbergRep_def :
    gl2SmoothSteinbergRep K E =
      (gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).quotient
        (locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag)
        (le_comap_gl2BorelLocConstConstSubmodule K E) := by
  rw [gl2SmoothSteinbergRep]

@[simp, grind =]
theorem gl2SmoothSteinbergRep_mk (g : GL (Fin 2) K)
    (f : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (1 : Kˣ × Kˣ →* Eˣ)) :
    gl2SmoothSteinbergRep K E g (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (gl2BorelLocConstInd K 1 g f) := by
  rw [gl2SmoothSteinbergRep_def]; rfl

variable (K E) in
/-- Canonical surjective $\mathrm{GL}_2(K)$-intertwining quotient map
$I^{\mathrm{sm}}_B(1) \twoheadrightarrow \mathrm{St}^{\mathrm{sm}}_E$. -/
noncomputable def gl2SmoothSteinbergMk :
    (gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).IntertwiningMap (gl2SmoothSteinbergRep K E) where
  toLinearMap :=
    (locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag).mkQ
  isIntertwining' g := LinearMap.ext fun f ↦ (gl2SmoothSteinbergRep_mk g f).symm

theorem gl2SmoothSteinbergMk_def :
    (gl2SmoothSteinbergMk K E).toLinearMap =
      (locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag).mkQ := by
  rw [gl2SmoothSteinbergMk]

@[simp, grind =]
theorem gl2SmoothSteinbergMk_apply
    (f : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (1 : Kˣ × Kˣ →* Eˣ)) :
    gl2SmoothSteinbergMk K E f = Submodule.Quotient.mk f := by
  change (gl2SmoothSteinbergMk K E).toLinearMap f = Submodule.Quotient.mk f
  rw [gl2SmoothSteinbergMk_def]; rfl

/-- The canonical quotient map $I^{\mathrm{sm}}_B(1) \to \mathrm{St}^{\mathrm{sm}}_E$ is
surjective. -/
theorem gl2SmoothSteinbergMk_surjective :
    Function.Surjective (gl2SmoothSteinbergMk K E) := by
  change Function.Surjective (gl2SmoothSteinbergMk K E).toLinearMap
  rw [gl2SmoothSteinbergMk_def]
  exact Submodule.mkQ_surjective _

@[simp, grind =]
theorem ker_gl2SmoothSteinbergMk :
    LinearMap.ker (gl2SmoothSteinbergMk K E).toLinearMap =
      locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag := by
  rw [gl2SmoothSteinbergMk_def, Submodule.ker_mkQ]

/-- The **$\alpha$-twisted smooth Steinberg representation**
$\mathrm{St}(\alpha) = (\alpha \circ \det) \otimes_E \mathrm{St}^{\mathrm{sm}}_E$ of
$\mathrm{GL}_2(K)$. -/
noncomputable def twistedSmoothSteinbergRep (α : Kˣ →* Eˣ) :
    Representation E (GL (Fin 2) K) (E ⊗[E] gl2SmoothSteinbergCarrier K E) :=
  (ofLinearCharacter (α.comp Matrix.GeneralLinearGroup.det)).tprod (gl2SmoothSteinbergRep K E)

theorem twistedSmoothSteinbergRep_def (α : Kˣ →* Eˣ) :
    twistedSmoothSteinbergRep α =
      (ofLinearCharacter (α.comp Matrix.GeneralLinearGroup.det)).tprod
        (gl2SmoothSteinbergRep K E) := by
  rw [twistedSmoothSteinbergRep]

@[simp, grind =]
theorem twistedSmoothSteinbergRep_tmul (α : Kˣ →* Eˣ) (g : GL (Fin 2) K) (c : E)
    (x : gl2SmoothSteinbergCarrier K E) :
    twistedSmoothSteinbergRep α g (c ⊗ₜ[E] x) =
      ((α (Matrix.GeneralLinearGroup.det g) : E) * c) ⊗ₜ[E] gl2SmoothSteinbergRep K E g x := by
  rw [twistedSmoothSteinbergRep_def, tprod_apply, _root_.TensorProduct.map_tmul,
    ofLinearCharacter_apply, MonoidHom.comp_apply]

variable {ι : Type*}

/-- The **locally analytic Steinberg representation**
$\mathrm{St}(\alpha, h_S) = \mathrm{St}(\alpha) \otimes_E \mathrm{alg}(h_S)$ of
$\mathrm{GL}_2(K)$ attached to embeddings `emb`, finite subset `S`, character `α`, and weight `h`.
-/
noncomputable def locallyAnalyticSteinbergRep (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    Representation E (GL (Fin 2) K)
      ((E ⊗[E] gl2SmoothSteinbergCarrier K E) ⊗[E] algWeightSubmodule E (↑S : Set ι) h) :=
  (twistedSmoothSteinbergRep α).tprod (algWeightRep emb S h)

theorem locallyAnalyticSteinbergRep_def (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    locallyAnalyticSteinbergRep emb S α h =
      (twistedSmoothSteinbergRep α).tprod (algWeightRep emb S h) := by
  rw [locallyAnalyticSteinbergRep]

@[simp, grind =]
theorem locallyAnalyticSteinbergRep_tmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (g : GL (Fin 2) K)
    (u : E ⊗[E] gl2SmoothSteinbergCarrier K E) (P : algWeightSubmodule E (↑S : Set ι) h) :
    locallyAnalyticSteinbergRep emb S α h g (u ⊗ₜ[E] P) =
      twistedSmoothSteinbergRep α g u ⊗ₜ[E] algWeightRep emb S h g P := by
  rw [locallyAnalyticSteinbergRep_def, tprod_apply, _root_.TensorProduct.map_tmul]

/-- Canonical $\mathrm{GL}_2(K)$-representation equivalence identifying
$\mathrm{St}^{\mathrm{sm}}_E \otimes_E F(\alpha, h_S)$ with $\mathrm{St}(\alpha, h_S) =
((\alpha \circ \det) \otimes_E \mathrm{St}^{\mathrm{sm}}_E) \otimes_E \mathrm{alg}(h_S)$ via tensor
commutativity and associativity. -/
noncomputable def locallyAnalyticSteinbergTprodEquiv (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    ((gl2SmoothSteinbergRep K E).tprod (locallyAlgWeightRep emb S α h)).Equiv
      (locallyAnalyticSteinbergRep emb S α h) :=
  let eLin : (gl2SmoothSteinbergCarrier K E ⊗[E]
      (E ⊗[E] algWeightSubmodule E (↑S : Set ι) h)) ≃ₗ[E]
      ((E ⊗[E] gl2SmoothSteinbergCarrier K E) ⊗[E] algWeightSubmodule E (↑S : Set ι) h) :=
    (_root_.TensorProduct.assoc E (gl2SmoothSteinbergCarrier K E) E
      (algWeightSubmodule E (↑S : Set ι) h)).symm.trans
      ((_root_.TensorProduct.comm E (gl2SmoothSteinbergCarrier K E) E).rTensor
        (algWeightSubmodule E (↑S : Set ι) h))
  Representation.Equiv.mk eLin fun g ↦ by
    apply _root_.TensorProduct.ext'
    intro x y
    refine _root_.TensorProduct.inductionOn
      (motive := fun z ↦
        (eLin.toLinearMap.comp (((gl2SmoothSteinbergRep K E).tprod
          (locallyAlgWeightRep emb S α h)) g)) (x ⊗ₜ[E] z) =
        ((locallyAnalyticSteinbergRep emb S α h g).comp eLin.toLinearMap) (x ⊗ₜ[E] z))
      y (fun c Q ↦ ?_) (fun y₁ y₂ h₁ h₂ ↦ ?_)
    · simp [eLin, locallyAlgWeightRep_tmul]
    · simp only [_root_.TensorProduct.tmul_add, map_add, h₁, h₂]

theorem locallyAnalyticSteinbergTprodEquiv_def (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    (locallyAnalyticSteinbergTprodEquiv emb S α h).toLinearEquiv =
      (_root_.TensorProduct.assoc E (gl2SmoothSteinbergCarrier K E) E
        (algWeightSubmodule E (↑S : Set ι) h)).symm.trans
        ((_root_.TensorProduct.comm E (gl2SmoothSteinbergCarrier K E) E).rTensor
          (algWeightSubmodule E (↑S : Set ι) h)) := by
  rw [locallyAnalyticSteinbergTprodEquiv]; rfl

@[simp, grind =]
theorem locallyAnalyticSteinbergTprodEquiv_tmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (x : gl2SmoothSteinbergCarrier K E) (c : E)
    (Q : algWeightSubmodule E (↑S : Set ι) h) :
    locallyAnalyticSteinbergTprodEquiv emb S α h (x ⊗ₜ[E] (c ⊗ₜ[E] Q)) =
      (c ⊗ₜ[E] x) ⊗ₜ[E] Q := by
  change (locallyAnalyticSteinbergTprodEquiv emb S α h).toLinearEquiv (x ⊗ₜ[E] (c ⊗ₜ[E] Q)) = _
  rw [locallyAnalyticSteinbergTprodEquiv_def]; rfl

@[simp, grind =]
theorem locallyAnalyticSteinbergTprodEquiv_symm_tmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (c : E) (x : gl2SmoothSteinbergCarrier K E)
    (Q : algWeightSubmodule E (↑S : Set ι) h) :
    (locallyAnalyticSteinbergTprodEquiv emb S α h).symm ((c ⊗ₜ[E] x) ⊗ₜ[E] Q) =
      x ⊗ₜ[E] (c ⊗ₜ[E] Q) := by
  change (locallyAnalyticSteinbergTprodEquiv emb S α h).toLinearEquiv.symm ((c ⊗ₜ[E] x) ⊗ₜ[E] Q) = _
  rw [locallyAnalyticSteinbergTprodEquiv_def]; rfl

/-- Constant-tensor $\mathrm{GL}_2(K)$-intertwining inclusion
$F(\alpha, h_S) \to I^{\mathrm{sm}}_B(1) \otimes_E F(\alpha, h_S)$ sending
$P \mapsto \mathbf{1} \otimes P$. -/
noncomputable def locallyAnalyticSteinbergConstInl (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    (locallyAlgWeightRep emb S α h).IntertwiningMap
      ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod (locallyAlgWeightRep emb S α h)) where
  toLinearMap :=
    ((locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag).rTensor
      (E ⊗[E] algWeightSubmodule E (↑S : Set ι) h)).comp
      (_root_.TensorProduct.lid E (E ⊗[E] algWeightSubmodule E (↑S : Set ι) h)).symm.toLinearMap
  isIntertwining' g := LinearMap.ext fun P ↦ by
    change locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E]
        locallyAlgWeightRep emb S α h g P =
      gl2BorelLocConstInd K 1 g
        (locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1) ⊗ₜ[E]
        locallyAlgWeightRep emb S α h g P
    congr 1
    apply Subtype.ext; funext x
    rw [coe_gl2BorelLocConstInd_apply, coe_locConstParabolicConstLinearMap_apply,
      coe_locConstParabolicConstLinearMap_apply]

@[simp, grind =]
theorem locallyAnalyticSteinbergConstInl_apply (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) (P : E ⊗[E] algWeightSubmodule E (↑S : Set ι) h) :
    locallyAnalyticSteinbergConstInl emb S α h P =
      locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E] P := by
  rw [locallyAnalyticSteinbergConstInl]; rfl

/-- Canonical surjective $\mathrm{GL}_2(K)$-intertwining quotient map
$q_{\mathrm{St}} : I^{\mathrm{sm}}_B(1) \otimes_E F(\alpha, h_S) \twoheadrightarrow
\mathrm{St}(\alpha, h_S)$. -/
noncomputable def locallyAnalyticSteinbergQuotMap (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod
      (locallyAlgWeightRep emb S α h)).IntertwiningMap
      (locallyAnalyticSteinbergRep emb S α h) :=
  (locallyAnalyticSteinbergTprodEquiv emb S α h).toIntertwiningMap.comp
    ((gl2SmoothSteinbergMk K E).rTensor (locallyAlgWeightRep emb S α h))

theorem locallyAnalyticSteinbergQuotMap_def (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    locallyAnalyticSteinbergQuotMap emb S α h =
      (locallyAnalyticSteinbergTprodEquiv emb S α h).toIntertwiningMap.comp
        ((gl2SmoothSteinbergMk K E).rTensor (locallyAlgWeightRep emb S α h)) := by
  rw [locallyAnalyticSteinbergQuotMap]

@[simp, grind =]
theorem locallyAnalyticSteinbergQuotMap_tmul (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ))
    (f : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (1 : Kˣ × Kˣ →* Eˣ))
    (c : E) (Q : algWeightSubmodule E (↑S : Set ι) h) :
    locallyAnalyticSteinbergQuotMap emb S α h (f ⊗ₜ[E] (c ⊗ₜ[E] Q)) =
      (c ⊗ₜ[E] Submodule.Quotient.mk f) ⊗ₜ[E] Q := by
  rw [locallyAnalyticSteinbergQuotMap_def, IntertwiningMap.comp_apply,
    IntertwiningMap.rTensor_apply, gl2SmoothSteinbergMk_apply,
    Equiv.coe_toIntertwiningMap, locallyAnalyticSteinbergTprodEquiv_tmul]

/-- Surjectivity of $q_{\mathrm{St}} : I^{\mathrm{sm}}_B(1) \otimes_E F(\alpha, h_S)
\twoheadrightarrow \mathrm{St}(\alpha, h_S)$. -/
theorem locallyAnalyticSteinbergQuotMap_surjective (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    Function.Surjective (locallyAnalyticSteinbergQuotMap emb S α h) := by
  rw [locallyAnalyticSteinbergQuotMap_def]
  refine (locallyAnalyticSteinbergTprodEquiv emb S α h).toLinearEquiv.surjective.comp ?_
  exact LinearMap.rTensor_surjective _ gl2SmoothSteinbergMk_surjective

/-- Right exactness kernel formula for $q_{\mathrm{St}}$:
$\ker q_{\mathrm{St}} = \mathrm{im}(P \mapsto \mathbf{1} \otimes P)$. -/
theorem ker_locallyAnalyticSteinbergQuotMap (emb : ι → (K →+* E)) (S : Finset ι)
    (α : Kˣ →* Eˣ) (h : (ι → ℤ) × (ι → ℤ)) :
    LinearMap.ker (locallyAnalyticSteinbergQuotMap emb S α h).toLinearMap =
      LinearMap.range (locallyAnalyticSteinbergConstInl emb S α h).toLinearMap := by
  let F := E ⊗[E] algWeightSubmodule E (↑S : Set ι) h
  let C := locConstParabolicConstSubmodule E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
  let cMap := locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
  have hker : LinearMap.ker (locallyAnalyticSteinbergQuotMap emb S α h).toLinearMap =
      LinearMap.ker (LinearMap.rTensor F C.mkQ) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change locallyAnalyticSteinbergQuotMap emb S α h x = 0 ↔ LinearMap.rTensor F C.mkQ x = 0
    rw [locallyAnalyticSteinbergQuotMap_def, IntertwiningMap.comp_apply,
      Equiv.coe_toIntertwiningMap]
    have hr : ((gl2SmoothSteinbergMk K E).rTensor (locallyAlgWeightRep emb S α h)) x =
        LinearMap.rTensor F C.mkQ x := by
      change (gl2SmoothSteinbergMk K E).toLinearMap.rTensor F x = LinearMap.rTensor F C.mkQ x
      rw [gl2SmoothSteinbergMk_def]
    rw [hr]
    exact (locallyAnalyticSteinbergTprodEquiv emb S α h).toLinearEquiv.map_eq_zero_iff
  rw [hker, rTensor_mkQ F C]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    refine _root_.TensorProduct.inductionOn
      (motive := fun w ↦ LinearMap.rTensor F C.subtype w ∈
        LinearMap.range (locallyAnalyticSteinbergConstInl emb S α h).toLinearMap)
      z (fun f₀ P ↦ ?_) ?_
    · rcases (mem_locConstParabolicConstSubmodule_iff E).mp f₀.2 with ⟨c, hc⟩
      have hf₀ : (f₀ : locConstParabolicIndSubmodule _ _ _) = c • cMap 1 := by
        apply Subtype.ext; funext g
        rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          coe_locConstParabolicConstLinearMap_apply, mul_one, hc g]
      refine ⟨c • P, ?_⟩
      change locallyAnalyticSteinbergConstInl emb S α h (c • P) =
        (f₀ : locConstParabolicIndSubmodule _ _ _) ⊗ₜ[E] P
      rw [locallyAnalyticSteinbergConstInl_apply, hf₀, _root_.TensorProduct.smul_tmul]
    · rintro _ _ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
      exact ⟨P₁ + P₂, by rw [map_add, hP₁, hP₂, map_add]⟩
  · rintro _ ⟨P, rfl⟩
    have h1 : cMap 1 ∈ C := by
      rw [mem_locConstParabolicConstSubmodule_iff]
      exact ⟨1, coe_locConstParabolicConstLinearMap_apply E _ _ 1⟩
    refine ⟨⟨cMap 1, h1⟩ ⊗ₜ[E] P, ?_⟩
    change LinearMap.rTensor F C.subtype (⟨cMap 1, h1⟩ ⊗ₜ[E] P) =
      locallyAnalyticSteinbergConstInl emb S α h P
    rw [locallyAnalyticSteinbergConstInl_apply]; rfl

end SteinbergDefs

/-! ### Steinberg quotient descent and injectivity criterion -/

section SteinbergDescent

variable {ι K E W : Type*} [CommRing K] [CommRing E]
  [TopologicalSpace (GL (Fin 2) K)] [ContinuousMul (GL (Fin 2) K)]
  [AddCommGroup W] [Module E W]

/-- The range of any $G'$-intertwining map is invariant under the target representation. -/
lemma le_comap_range_intertwiningMap {G' V' W' : Type*} [Monoid G']
    [AddCommGroup V'] [Module E V'] [AddCommGroup W'] [Module E W']
    {ρ₁ : Representation E G' V'} {ρ₂ : Representation E G' W'}
    (f : ρ₁.IntertwiningMap ρ₂) (g : G') :
    LinearMap.range f.toLinearMap ≤ (LinearMap.range f.toLinearMap).comap (ρ₂ g) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨ρ₁ g v, LinearMap.congr_fun (f.isIntertwining' g) v⟩

/-- Given $\mathrm{GL}_2(K)$-intertwining maps $\iota_F : F(\alpha, h_S) \to W$ and
$\mu_{\mathrm{sm}} : I^{\mathrm{sm}}_B(1) \otimes_E F(\alpha, h_S) \to W$ satisfying
$\mu_{\mathrm{sm}}(\mathbf{1} \otimes P) = \iota_F(P)$ for all $P$, `locallyAnalyticSteinbergDesc`
is the unique descended $\mathrm{GL}_2(K)$-intertwining map
$\overline{\mu} : \mathrm{St}(\alpha, h_S) \to W / \mathrm{im}(\iota_F)$ factoring
$\mathrm{quot}_{\mathrm{im}(\iota_F)} \circ \mu_{\mathrm{sm}}$ through $q_{\mathrm{St}}$. -/
noncomputable def locallyAnalyticSteinbergDesc {emb : ι → (K →+* E)} {S : Finset ι}
    {α : Kˣ →* Eˣ} {h : (ι → ℤ) × (ι → ℤ)} {ρW : Representation E (GL (Fin 2) K) W}
    (ιF : (locallyAlgWeightRep emb S α h).IntertwiningMap ρW)
    (μsm : ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod
      (locallyAlgWeightRep emb S α h)).IntertwiningMap ρW)
    (hcompat : ∀ P : E ⊗[E] algWeightSubmodule E (↑S : Set ι) h,
      μsm (locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E] P) =
        ιF P) :
    (locallyAnalyticSteinbergRep emb S α h).IntertwiningMap
      (ρW.quotient (LinearMap.range ιF.toLinearMap) (le_comap_range_intertwiningMap ιF)) := by
  let qSt := locallyAnalyticSteinbergQuotMap emb S α h
  let Wmod : Submodule E W := LinearMap.range ιF.toLinearMap
  let eQuot := qSt.toLinearMap.quotKerEquivOfSurjective
    (locallyAnalyticSteinbergQuotMap_surjective emb S α h)
  let barLin : ((E ⊗[E] gl2SmoothSteinbergCarrier K E) ⊗[E]
      algWeightSubmodule E (↑S : Set ι) h) →ₗ[E] (W ⧸ Wmod) :=
    ((LinearMap.ker qSt.toLinearMap).liftQ (Wmod.mkQ.comp μsm.toLinearMap) (by
      rw [ker_locallyAnalyticSteinbergQuotMap]
      rintro _ ⟨P, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change Wmod.mkQ (μsm (locallyAnalyticSteinbergConstInl emb S α h P)) = 0
      rw [locallyAnalyticSteinbergConstInl_apply, hcompat P, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self ιF.toLinearMap P)).comp
      eQuot.symm.toLinearMap
  have hbar_apply : ∀ z, barLin (qSt z) = Wmod.mkQ (μsm z) := fun z ↦ by
    dsimp only [barLin, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have he : eQuot.symm (qSt z) = Submodule.Quotient.mk z :=
      eQuot.symm_apply_eq.mpr rfl
    rw [he]; rfl
  refine ⟨barLin, fun g ↦ LinearMap.ext fun y ↦ ?_⟩
  rcases locallyAnalyticSteinbergQuotMap_surjective emb S α h y with ⟨x, rfl⟩
  change barLin (locallyAnalyticSteinbergRep emb S α h g (qSt x)) =
    (ρW.quotient Wmod (le_comap_range_intertwiningMap ιF)) g (barLin (qSt x))
  have hq : qSt (((gl2BorelLocConstInd K 1).tprod (locallyAlgWeightRep emb S α h)) g x) =
      locallyAnalyticSteinbergRep emb S α h g (qSt x) :=
    LinearMap.congr_fun (qSt.isIntertwining' g) x
  rw [← hq, hbar_apply, hbar_apply]
  have hμ : μsm (((gl2BorelLocConstInd K 1).tprod (locallyAlgWeightRep emb S α h)) g x) =
      ρW g (μsm x) :=
    LinearMap.congr_fun (μsm.isIntertwining' g) x
  rw [hμ]; rfl

@[simp, grind =]
theorem locallyAnalyticSteinbergDesc_quotMap {emb : ι → (K →+* E)} {S : Finset ι}
    {α : Kˣ →* Eˣ} {h : (ι → ℤ) × (ι → ℤ)} {ρW : Representation E (GL (Fin 2) K) W}
    (ιF : (locallyAlgWeightRep emb S α h).IntertwiningMap ρW)
    (μsm : ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod
      (locallyAlgWeightRep emb S α h)).IntertwiningMap ρW)
    (hcompat : ∀ P : E ⊗[E] algWeightSubmodule E (↑S : Set ι) h,
      μsm (locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E] P) =
        ιF P)
    (x : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (1 : Kˣ × Kˣ →* Eˣ) ⊗[E] (E ⊗[E] algWeightSubmodule E (↑S : Set ι) h)) :
    locallyAnalyticSteinbergDesc ιF μsm hcompat
      (locallyAnalyticSteinbergQuotMap emb S α h x) =
      (Submodule.Quotient.mk (p := LinearMap.range ιF.toLinearMap) (μsm x)) := by
  change (locallyAnalyticSteinbergDesc ιF μsm hcompat).toLinearMap
      (locallyAnalyticSteinbergQuotMap emb S α h x) = _
  rw [locallyAnalyticSteinbergDesc]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  let qSt := locallyAnalyticSteinbergQuotMap emb S α h
  have he : (qSt.toLinearMap.quotKerEquivOfSurjective
      (locallyAnalyticSteinbergQuotMap_surjective emb S α h)).symm (qSt x) =
      Submodule.Quotient.mk x :=
    (qSt.toLinearMap.quotKerEquivOfSurjective
      (locallyAnalyticSteinbergQuotMap_surjective emb S α h)).symm_apply_eq.mpr rfl
  rw [he]; rfl

theorem locallyAnalyticSteinbergDesc_def {emb : ι → (K →+* E)} {S : Finset ι}
    {α : Kˣ →* Eˣ} {h : (ι → ℤ) × (ι → ℤ)} {ρW : Representation E (GL (Fin 2) K) W}
    (ιF : (locallyAlgWeightRep emb S α h).IntertwiningMap ρW)
    (μsm : ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod
      (locallyAlgWeightRep emb S α h)).IntertwiningMap ρW)
    (hcompat : ∀ P : E ⊗[E] algWeightSubmodule E (↑S : Set ι) h,
      μsm (locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E] P) =
        ιF P) :
    (locallyAnalyticSteinbergDesc ιF μsm hcompat).toLinearMap.comp
      (locallyAnalyticSteinbergQuotMap emb S α h).toLinearMap =
      (LinearMap.range ιF.toLinearMap).mkQ.comp μsm.toLinearMap :=
  LinearMap.ext (locallyAnalyticSteinbergDesc_quotMap ιF μsm hcompat)

/-- Existence and uniqueness of the $\mathrm{GL}_2(K)$-intertwining Steinberg descent map
$\overline{\mu} : \mathrm{St}(\alpha, h_S) \to W / \mathrm{im}(\iota_F)$. -/
theorem existsUnique_locallyAnalyticSteinbergIntertwiningMap {emb : ι → (K →+* E)} {S : Finset ι}
    {α : Kˣ →* Eˣ} {h : (ι → ℤ) × (ι → ℤ)} {ρW : Representation E (GL (Fin 2) K) W}
    (ιF : (locallyAlgWeightRep emb S α h).IntertwiningMap ρW)
    (μsm : ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod
      (locallyAlgWeightRep emb S α h)).IntertwiningMap ρW)
    (hcompat : ∀ P : E ⊗[E] algWeightSubmodule E (↑S : Set ι) h,
      μsm (locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E] P) =
        ιF P) :
    ∃! barμ : (locallyAnalyticSteinbergRep emb S α h).IntertwiningMap
        (ρW.quotient (LinearMap.range ιF.toLinearMap) (le_comap_range_intertwiningMap ιF)),
      ∀ x, barμ (locallyAnalyticSteinbergQuotMap emb S α h x) =
        (Submodule.Quotient.mk (p := LinearMap.range ιF.toLinearMap) (μsm x)) := by
  refine ⟨locallyAnalyticSteinbergDesc ιF μsm hcompat,
    locallyAnalyticSteinbergDesc_quotMap ιF μsm hcompat, fun ν hν ↦ ?_⟩
  apply IntertwiningMap.ext; apply LinearMap.ext; intro y
  rcases locallyAnalyticSteinbergQuotMap_surjective emb S α h y with ⟨x, rfl⟩
  exact (hν x).trans (locallyAnalyticSteinbergDesc_quotMap ιF μsm hcompat x).symm

/-- Exact injectivity criterion for the Steinberg descent map $\overline{\mu} :
\mathrm{St}(\alpha, h_S) \to W / \mathrm{im}(\iota_F)$: $\overline{\mu}$ is injective if and only if
$\mu_{\mathrm{sm}}^{-1}(\mathrm{im}\,\iota_F) \subseteq \ker q_{\mathrm{St}}$. -/
theorem locallyAnalyticSteinbergDesc_injective_iff {emb : ι → (K →+* E)} {S : Finset ι}
    {α : Kˣ →* Eˣ} {h : (ι → ℤ) × (ι → ℤ)} {ρW : Representation E (GL (Fin 2) K) W}
    (ιF : (locallyAlgWeightRep emb S α h).IntertwiningMap ρW)
    (μsm : ((gl2BorelLocConstInd K (1 : Kˣ × Kˣ →* Eˣ)).tprod
      (locallyAlgWeightRep emb S α h)).IntertwiningMap ρW)
    (hcompat : ∀ P : E ⊗[E] algWeightSubmodule E (↑S : Set ι) h,
      μsm (locConstParabolicConstLinearMap E (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag 1 ⊗ₜ[E] P) =
        ιF P) :
    Function.Injective (locallyAnalyticSteinbergDesc ιF μsm hcompat) ↔
      (LinearMap.range ιF.toLinearMap).comap μsm.toLinearMap ≤
        LinearMap.ker (locallyAnalyticSteinbergQuotMap emb S α h).toLinearMap := by
  let barμ := locallyAnalyticSteinbergDesc ιF μsm hcompat
  let qSt := locallyAnalyticSteinbergQuotMap emb S α h
  change Function.Injective barμ.toLinearMap ↔ _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun hinj x hx ↦ ?_, fun hle y hy ↦ ?_⟩
  · rw [Submodule.mem_comap] at hx
    have h0 : barμ (qSt x) = 0 := by
      rw [locallyAnalyticSteinbergDesc_quotMap, Submodule.Quotient.mk_eq_zero]
      exact hx
    exact hinj (qSt x) h0
  · rcases locallyAnalyticSteinbergQuotMap_surjective emb S α h y with ⟨x, rfl⟩
    have hy' : locallyAnalyticSteinbergDesc ιF μsm hcompat (qSt x) = 0 := hy
    rw [locallyAnalyticSteinbergDesc_quotMap, Submodule.Quotient.mk_eq_zero] at hy'
    exact LinearMap.mem_ker.mp (hle hy')

end SteinbergDescent

/-! ### Companion direct-sum images and locally $S$-analytic quotients -/

section CompanionSumQuotient

variable {E : Type*} [CommRing E]

/-- The image of the combined direct-sum linear map $\bigoplus_{\tau \in S} \theta_\tau :
\bigoplus_{\tau \in S} I_\tau \to I$ equals the submodule sum
$\bigsqcup_{\tau \in S} \mathrm{im}(\theta_\tau) \le I$. -/
theorem range_directSumToModule_eq_iSup {ι I : Type*} [DecidableEq ι]
    [AddCommGroup I] [Module E I] {S : Finset ι} {Iτ : S → Type*}
    [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)] (θ : ∀ τ : S, Iτ τ →ₗ[E] I) :
    LinearMap.range (DirectSum.toModule E S I θ) = ⨆ τ : S, LinearMap.range (θ τ) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine DirectSum.induction_on x ?_ (fun τ y ↦ ?_) (fun x₁ x₂ hx hy ↦ ?_)
    · rw [map_zero]; exact zero_mem _
    · change DirectSum.toModule E S I θ (DirectSum.lof E S Iτ τ y) ∈ _
      rw [DirectSum.toModule_lof]
      exact Submodule.mem_iSup_of_mem τ (LinearMap.mem_range_self (θ τ) y)
    · rw [map_add]; exact add_mem hx hy
  · refine iSup_le fun τ ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨DirectSum.lof E S Iτ τ y, DirectSum.toModule_lof E τ y⟩

namespace PartiallyAnalytic

variable {G 𝔤 ι I : Type*} [Group G] [LieRing 𝔤] [LieAlgebra E 𝔤]
  [AddCommGroup I] [Module E I]

/-- Quotient partially locally analytic representation
$I / \bigsqcup_{\tau \in S} \mathrm{im}(\theta_\tau)$ modulo the sum of a finite family of $G$- and
$\mathfrak{g}_\sigma$-stable companion images. -/
noncomputable def companionSumQuotient (P : PartiallyAnalytic E G 𝔤 ι I)
    (S : Finset ι) {Iτ : S → Type*} [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)]
    (θ : ∀ τ : S, Iτ τ →ₗ[E] I)
    (hG : ∀ (τ : S) (g : G) {v : I}, v ∈ LinearMap.range (θ τ) → P.rep g v ∈ LinearMap.range (θ τ))
    (h𝔤 : ∀ (τ : S) (σ : ι) (X : 𝔤) {v : I},
      v ∈ LinearMap.range (θ τ) → P.lieAct σ X v ∈ LinearMap.range (θ τ)) :
    PartiallyAnalytic E G 𝔤 ι (I ⧸ (⨆ τ : S, LinearMap.range (θ τ))) :=
  P.quotient (⨆ τ : S, LinearMap.range (θ τ))
    (fun g {v} hv ↦ by
      have hle : (⨆ τ : S, LinearMap.range (θ τ)) ≤
          (⨆ τ : S, LinearMap.range (θ τ)).comap (P.rep g) :=
        iSup_le fun τ _ hx ↦ Submodule.mem_iSup_of_mem τ (hG τ g hx)
      exact hle hv)
    (fun σ X {v} hv ↦ by
      have hle : (⨆ τ : S, LinearMap.range (θ τ)) ≤
          (⨆ τ : S, LinearMap.range (θ τ)).comap (P.lieAct σ X) :=
        iSup_le fun τ _ hx ↦ Submodule.mem_iSup_of_mem τ (h𝔤 τ σ X hx)
      exact hle hv)

theorem companionSumQuotient_def (P : PartiallyAnalytic E G 𝔤 ι I)
    (S : Finset ι) {Iτ : S → Type*} [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)]
    (θ : ∀ τ : S, Iτ τ →ₗ[E] I)
    (hG : ∀ (τ : S) (g : G) {v : I}, v ∈ LinearMap.range (θ τ) → P.rep g v ∈ LinearMap.range (θ τ))
    (h𝔤 : ∀ (τ : S) (σ : ι) (X : 𝔤) {v : I},
      v ∈ LinearMap.range (θ τ) → P.lieAct σ X v ∈ LinearMap.range (θ τ)) :
    P.companionSumQuotient S θ hG h𝔤 =
      P.quotient (⨆ τ : S, LinearMap.range (θ τ))
        (fun g {v} hv ↦ by
          have hle : (⨆ τ : S, LinearMap.range (θ τ)) ≤
              (⨆ τ : S, LinearMap.range (θ τ)).comap (P.rep g) :=
            iSup_le fun τ _ hx ↦ Submodule.mem_iSup_of_mem τ (hG τ g hx)
          exact hle hv)
        (fun σ X {v} hv ↦ by
          have hle : (⨆ τ : S, LinearMap.range (θ τ)) ≤
              (⨆ τ : S, LinearMap.range (θ τ)).comap (P.lieAct σ X) :=
            iSup_le fun τ _ hx ↦ Submodule.mem_iSup_of_mem τ (h𝔤 τ σ X hx)
          exact hle hv) := by
  rw [companionSumQuotient]

@[simp, grind =]
theorem companionSumQuotient_rep_mk (P : PartiallyAnalytic E G 𝔤 ι I)
    (S : Finset ι) {Iτ : S → Type*} [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)]
    (θ : ∀ τ : S, Iτ τ →ₗ[E] I)
    (hG : ∀ (τ : S) (g : G) {v : I}, v ∈ LinearMap.range (θ τ) → P.rep g v ∈ LinearMap.range (θ τ))
    (h𝔤 : ∀ (τ : S) (σ : ι) (X : 𝔤) {v : I},
      v ∈ LinearMap.range (θ τ) → P.lieAct σ X v ∈ LinearMap.range (θ τ))
    (g : G) (v : I) :
    (P.companionSumQuotient S θ hG h𝔤).rep g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (P.rep g v) := by
  rw [companionSumQuotient_def, quotient_rep_mk]

@[simp, grind =]
theorem companionSumQuotient_lieAct_mk (P : PartiallyAnalytic E G 𝔤 ι I)
    (S : Finset ι) {Iτ : S → Type*} [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)]
    (θ : ∀ τ : S, Iτ τ →ₗ[E] I)
    (hG : ∀ (τ : S) (g : G) {v : I}, v ∈ LinearMap.range (θ τ) → P.rep g v ∈ LinearMap.range (θ τ))
    (h𝔤 : ∀ (τ : S) (σ : ι) (X : 𝔤) {v : I},
      v ∈ LinearMap.range (θ τ) → P.lieAct σ X v ∈ LinearMap.range (θ τ))
    (σ : ι) (X : 𝔤) (v : I) :
    (P.companionSumQuotient S θ hG h𝔤).lieAct σ X (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (P.lieAct σ X v) := by
  rw [companionSumQuotient_def, quotient_lieAct_mk]

@[simp, grind =]
theorem companionSumQuotient_anSubmodule (P : PartiallyAnalytic E G 𝔤 ι I)
    (S : Finset ι) {Iτ : S → Type*} [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)]
    (θ : ∀ τ : S, Iτ τ →ₗ[E] I)
    (hG : ∀ (τ : S) (g : G) {v : I}, v ∈ LinearMap.range (θ τ) → P.rep g v ∈ LinearMap.range (θ τ))
    (h𝔤 : ∀ (τ : S) (σ : ι) (X : 𝔤) {v : I},
      v ∈ LinearMap.range (θ τ) → P.lieAct σ X v ∈ LinearMap.range (θ τ))
    (J : Set ι) :
    (P.companionSumQuotient S θ hG h𝔤).anSubmodule J =
      (P.anSubmodule J).map (⨆ τ : S, LinearMap.range (θ τ)).mkQ := by
  rw [companionSumQuotient_def, quotient_anSubmodule]

/-- If $I$ is locally $S$-analytic and each $\mathrm{im}(\theta_\tau)$ is $G$- and
$\mathfrak{g}_\sigma$-stable, then $I / \bigsqcup_{\tau \in S} \mathrm{im}(\theta_\tau)$ is locally
$S$-analytic. -/
theorem isLocallyAnalyticAt_companionSumQuotient
    {P : PartiallyAnalytic E G 𝔤 ι I} {S : Finset ι}
    (hS : P.IsLocallyAnalyticAt (↑S : Set ι))
    {Iτ : S → Type*} [∀ τ, AddCommGroup (Iτ τ)] [∀ τ, Module E (Iτ τ)]
    (θ : ∀ τ : S, Iτ τ →ₗ[E] I)
    (hG : ∀ (τ : S) (g : G) {v : I}, v ∈ LinearMap.range (θ τ) → P.rep g v ∈ LinearMap.range (θ τ))
    (h𝔤 : ∀ (τ : S) (σ : ι) (X : 𝔤) {v : I},
      v ∈ LinearMap.range (θ τ) → P.lieAct σ X v ∈ LinearMap.range (θ τ)) :
    (P.companionSumQuotient S θ hG h𝔤).IsLocallyAnalyticAt (↑S : Set ι) := by
  rw [companionSumQuotient_def]
  exact hS.quotient _ _ _

end PartiallyAnalytic

end CompanionSumQuotient

end Representation

/-! ### Level-$2$ congruence topology and discrete / congruence nontriviality witnesses -/

namespace Matrix.GeneralLinearGroup

/-- The level-$2$ congruence topology on $\mathrm{GL}_2(\mathbb{Z})$, defined as the pullback of the
discrete topology on $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$ along reduction modulo $2$. -/
@[instance_reducible]
def modTwoCongruenceTopology : TopologicalSpace (GL (Fin 2) ℤ) :=
  TopologicalSpace.induced
    (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))) (⊥ : TopologicalSpace _)

theorem modTwoCongruenceTopology_def :
    modTwoCongruenceTopology =
      TopologicalSpace.induced
        (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))) (⊥ : TopologicalSpace _) := by
  rw [modTwoCongruenceTopology]

/-- Equipped with `modTwoCongruenceTopology`, $\mathrm{GL}_2(\mathbb{Z})$ is a topological group. -/
theorem isTopologicalGroup_modTwoCongruenceTopology :
    @IsTopologicalGroup (GL (Fin 2) ℤ) modTwoCongruenceTopology _ := by
  rw [modTwoCongruenceTopology_def]
  let _ : TopologicalSpace (GL (Fin 2) (ZMod 2)) := ⊥
  have _ : DiscreteTopology (GL (Fin 2) (ZMod 2)) := ⟨rfl⟩
  have _ : IsTopologicalGroup (GL (Fin 2) (ZMod 2)) := {}
  exact isTopologicalGroup_induced (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2)))

/-- Equipped with `modTwoCongruenceTopology`, multiplication on $\mathrm{GL}_2(\mathbb{Z})$ is
continuous. -/
theorem continuousMul_modTwoCongruenceTopology :
    @ContinuousMul (GL (Fin 2) ℤ) modTwoCongruenceTopology _ :=
  (isTopologicalGroup_modTwoCongruenceTopology).toContinuousMul

end Matrix.GeneralLinearGroup

namespace Representation

section SteinbergNontriviality

private noncomputable def borelIndicatorAlg (K E : Type*) [CommRing K] [CommRing E] :
    algParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag (1 : Kˣ × Kˣ →* Eˣ) := by
  classical
  refine ⟨fun g ↦ if g ∈ TauCeti.GL2Borel K then 1 else 0,
    mem_algParabolicIndSubmodule_iff.mpr fun b g ↦ ?_⟩
  have hmem : (b : GL (Fin 2) K) * g ∈ TauCeti.GL2Borel K ↔ g ∈ TauCeti.GL2Borel K :=
    (TauCeti.GL2Borel K).mul_mem_cancel_left b.2
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, hmem]

private theorem borelIndicatorAlg_one (K E : Type*) [CommRing K] [CommRing E] :
    (borelIndicatorAlg K E : GL (Fin 2) K → E) 1 = 1 := by
  classical
  change (if (1 : GL (Fin 2) K) ∈ TauCeti.GL2Borel K then (1 : E) else 0) = 1
  simp [(TauCeti.GL2Borel K).one_mem]

private theorem borelIndicatorAlg_of_notMem {K E : Type*} [CommRing K] [CommRing E]
    {g : GL (Fin 2) K} (hg : g ∉ TauCeti.GL2Borel K) :
    (borelIndicatorAlg K E : GL (Fin 2) K → E) g = 0 := by
  classical
  change (if g ∈ TauCeti.GL2Borel K then (1 : E) else 0) = 0
  simp [hg]

/-- When $K$ and $E$ are nontrivial commutative rings and $\mathrm{GL}_2(K)$ carries the discrete
topology, the smooth Steinberg representation $\mathrm{St}^{\mathrm{sm}}_E$ is a nontrivial
$E$-module. -/
theorem nontrivial_gl2SmoothSteinberg_of_discrete (K E : Type*) [CommRing K] [CommRing E]
    [Nontrivial K] [Nontrivial E] [TopologicalSpace (GL (Fin 2) K)]
    [DiscreteTopology (GL (Fin 2) K)] :
    Nontrivial (gl2SmoothSteinbergCarrier K E) := by
  classical
  let indSm : locConstParabolicIndSubmodule (TauCeti.GL2Borel K) TauCeti.GL2Borel.diag
      (1 : Kˣ × Kˣ →* Eˣ) :=
    ⟨borelIndicatorAlg K E, mem_locConstParabolicIndSubmodule_iff.mpr
      ⟨mem_algParabolicIndSubmodule_iff.mp (borelIndicatorAlg K E).2,
        IsLocallyConstant.of_discrete _⟩⟩
  refine ⟨⟨Submodule.Quotient.mk indSm, 0, fun h0 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, mem_locConstParabolicConstSubmodule_iff] at h0
  rcases h0 with ⟨c, hc⟩
  have h1 : (1 : E) = c := (borelIndicatorAlg_one K E).symm.trans (hc 1)
  have hw_notMem : TauCeti.GL2WeylElement K ∉ TauCeti.GL2Borel K := by
    rw [TauCeti.GL2Borel.mem_iff]
    change (TauCeti.GL2WeylElement K : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0
    simp
  have hw : (0 : E) = c :=
    (borelIndicatorAlg_of_notMem hw_notMem).symm.trans (hc (TauCeti.GL2WeylElement K))
  exact one_ne_zero (h1.trans hw.symm)

/-- Over any nontrivial commutative ring $E$, the algebraic Steinberg quotient
$I^{\mathrm{alg}}_B(1) / (E \cdot \mathbf{1})$ of $\mathrm{GL}_2(\mathbb{Z})$ is a nontrivial
$E$-module. -/
theorem nontrivial_gl2BorelAlgSteinberg_int (E : Type*) [CommRing E] [Nontrivial E] :
    Nontrivial
      (algParabolicIndSubmodule (TauCeti.GL2Borel ℤ) TauCeti.GL2Borel.diag (1 : ℤˣ × ℤˣ →* Eˣ) ⧸
        algParabolicConstSubmodule E (TauCeti.GL2Borel ℤ) TauCeti.GL2Borel.diag) := by
  let γ : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.oppBorelMk 1 1 2
  have hγ_notMem : γ ∉ TauCeti.GL2Borel ℤ := by
    rw [TauCeti.GL2Borel.mem_iff]
    change (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0
    simp [γ]
  refine ⟨⟨Submodule.Quotient.mk (borelIndicatorAlg ℤ E), 0, fun h0 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, mem_algParabolicConstSubmodule_iff] at h0
  rcases h0 with ⟨c, hc⟩
  have h1 : (1 : E) = c := (borelIndicatorAlg_one ℤ E).symm.trans (hc 1)
  have hγ : (0 : E) = c := (borelIndicatorAlg_of_notMem hγ_notMem).symm.trans (hc γ)
  exact one_ne_zero (h1.trans hγ.symm)

/-- Over any nontrivial commutative ring $E$, equipping $\mathrm{GL}_2(\mathbb{Z})$ with the
level-$2$ congruence topology `Matrix.GeneralLinearGroup.modTwoCongruenceTopology`, the quotient
$I^{\mathrm{alg}}_B(1) / I^{\mathrm{sm}}_B(1)$ is a nontrivial $E$-module. -/
theorem nontrivial_gl2BorelAlgModLocConst_int_modTwo (E : Type*) [CommRing E] [Nontrivial E] :
    let _ : TopologicalSpace (GL (Fin 2) ℤ) := Matrix.GeneralLinearGroup.modTwoCongruenceTopology
    let _ : ContinuousMul (GL (Fin 2) ℤ) :=
      Matrix.GeneralLinearGroup.continuousMul_modTwoCongruenceTopology
    Nontrivial
      (algParabolicIndSubmodule (TauCeti.GL2Borel ℤ) TauCeti.GL2Borel.diag (1 : ℤˣ × ℤˣ →* Eˣ) ⧸
        LinearMap.range
          (locConstParabolicIndIncl (TauCeti.GL2Borel ℤ) TauCeti.GL2Borel.diag
            (1 : ℤˣ × ℤˣ →* Eˣ)).toLinearMap) := by
  let tG : TopologicalSpace (GL (Fin 2) ℤ) := Matrix.GeneralLinearGroup.modTwoCongruenceTopology
  let _ : ContinuousMul (GL (Fin 2) ℤ) :=
    Matrix.GeneralLinearGroup.continuousMul_modTwoCongruenceTopology
  let red₂ : GL (Fin 2) ℤ →* GL (Fin 2) (ZMod 2) :=
    Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))
  let γ : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.oppBorelMk 1 1 2
  have hγ_notMem : γ ∉ TauCeti.GL2Borel ℤ := by
    rw [TauCeti.GL2Borel.mem_iff]
    change (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0
    simp [γ]
  have hred : red₂ γ = red₂ 1 := by
    rw [map_one]
    apply Units.ext; ext i j
    have h2 : (2 : ZMod 2) = 0 := by decide
    fin_cases i <;> fin_cases j <;> simp [red₂, γ, h2]
  refine ⟨⟨Submodule.Quotient.mk (borelIndicatorAlg ℤ E), 0, fun h0 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h0
  rcases h0 with ⟨f, hf⟩
  have hf_eq : (f : GL (Fin 2) ℤ → E) = (borelIndicatorAlg ℤ E : GL (Fin 2) ℤ → E) := by
    have hv := congrArg Subtype.val hf
    rwa [IntertwiningMap.coe_toLinearMap, coe_locConstParabolicIndIncl_apply] at hv
  let S₀ : Set (GL (Fin 2) ℤ) :=
    (borelIndicatorAlg ℤ E : GL (Fin 2) ℤ → E) ⁻¹' {(borelIndicatorAlg ℤ E : GL (Fin 2) ℤ → E) 1}
  have hlc : @IsLocallyConstant (GL (Fin 2) ℤ) E tG (borelIndicatorAlg ℤ E : GL (Fin 2) ℤ → E) :=
    hf_eq ▸ (mem_locConstParabolicIndSubmodule_iff.mp f.2).2
  have hopen : @IsOpen (GL (Fin 2) ℤ) Matrix.GeneralLinearGroup.modTwoCongruenceTopology S₀ :=
    hlc _
  rw [Matrix.GeneralLinearGroup.modTwoCongruenceTopology_def] at hopen
  rcases (@isOpen_induced_iff (GL (Fin 2) ℤ) (GL (Fin 2) (ZMod 2))
      (⊥ : TopologicalSpace (GL (Fin 2) (ZMod 2))) S₀ red₂).mp hopen
    with ⟨U, _, hU⟩
  have h1mem : (1 : GL (Fin 2) ℤ) ∈ red₂ ⁻¹' U := by
    have hself : (1 : GL (Fin 2) ℤ) ∈ S₀ := rfl
    rwa [hU]
  have hγmem : γ ∈ S₀ := by
    rw [← hU]
    change red₂ γ ∈ U
    rwa [hred]
  have hfγ : (borelIndicatorAlg ℤ E : GL (Fin 2) ℤ → E) γ =
      (borelIndicatorAlg ℤ E : GL (Fin 2) ℤ → E) 1 := hγmem
  rw [borelIndicatorAlg_of_notMem hγ_notMem, borelIndicatorAlg_one ℤ E] at hfγ
  exact zero_ne_one hfγ

end SteinbergNontriviality

end Representation
