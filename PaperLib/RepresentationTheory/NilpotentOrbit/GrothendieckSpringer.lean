module

public import PaperLib.RepresentationTheory.Lie.TriangularDecomposition

/-!
# Parabolic Grothendieck--Springer Resolution and Parabolic Steinberg Variety

This module develops the set-theoretic, linear-algebraic, and Lie-algebraic foundations of the
parabolic Grothendieck--Springer incidence locus $\widetilde{\mathfrak{g}}_P$, the parabolic
Grothendieck--Springer fiber product
$X_{P,B} \simeq \widetilde{\mathfrak{g}}_B \times_{\mathfrak{g}} \widetilde{\mathfrak{g}}_P$ with
its canonical flag, Lie algebra, and factor projections and intersection fiber subobjects, the
parabolic Steinberg locus $Z_P \subseteq X_{P,B}$, Steinberg weight components
$\mathscr{T}_w(\mathfrak{z}_{L_P})$ with exact Levi right-coset and block-stabilizer
characterizations, Bruhat fiber submodules and component dimension formulas, the rank-nullity
tangent-space smoothness criterion, equidimensional parabolic Lie-subalgebra flag bundles
(`PaperLib.LieAlgebra.ParabolicDecomposition.IsEquidimFlagBundle`), and the Weyl-conjugate flag
bundle realization on $\mathfrak{sl}_3(R)$.

## Main definitions

* `PaperLib.Equiv.Perm.blockStabilizerSubgroup`: the subgroup $W_\beta \le \mathrm{Perm}(\iota)$
  stabilizing a block partition $\beta : \iota \to B$.
* `PaperLib.LieAlgebra.parabolicGrothendieckSpringer`,
  `PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj`,
  `PaperLib.LieAlgebra.parabolicGrothendieckSpringerFlagProj`: the locus
  $\widetilde{\mathfrak{g}}_P$ and its canonical projections $q_P$ and $\pi_P$.
* `PaperLib.LieAlgebra.parabolicFiberProduct`,
  `PaperLib.LieAlgebra.parabolicFiberProductBorelProj`,
  `PaperLib.LieAlgebra.parabolicFiberProductParabolicProj`,
  `PaperLib.LieAlgebra.parabolicFiberProductLieProj`,
  `PaperLib.LieAlgebra.parabolicFiberProductToBorelResolution`,
  `PaperLib.LieAlgebra.parabolicFiberProductToParabolicResolution`,
  `PaperLib.LieAlgebra.parabolicFiberProductEquivPullback`,
  `PaperLib.LieAlgebra.parabolicSteinbergLocus`,
  `PaperLib.LieAlgebra.parabolicFiberProductSubmodule`,
  `PaperLib.LieAlgebra.parabolicFiberProductLieSubalgebra`: the fiber product $X_{P,B}$, canonical
  projections, pullback equivalence, Steinberg locus $Z_P$, and fiber intersection subobjects.
* `PaperLib.LieAlgebra.steinbergWeightComponent`: the $w$-Steinberg weight graph
  $\mathscr{T}_w(\mathfrak{z}_{L_P}) \subseteq (\iota \to E) \times (\iota \to E)$.
* `PaperLib.LieAlgebra.ParabolicDecomposition.bruhatFiberSubmodule`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.bruhatOrbitDim`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.vectorBundleFiberDim`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.fiberProductComponentDim`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.steinbergComponentDim`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.IsEquidimFlagBundle`: Bruhat fiber submodules, orbit
  and component dimensions, and equidimensional parabolic flag bundles.

## Main results

* `PaperLib.Equiv.Perm.mul_inv_mem_iff_rightCoset_eq`,
  `PaperLib.LieAlgebra.steinbergWeightComponent_eq_iff_mul_inv_mem`,
  `PaperLib.LieAlgebra.steinbergWeightComponent_eq_iff_rightCoset_eq`,
  `PaperLib.LieAlgebra.steinbergWeightComponent_eq_iff_mem_blockStabilizerSubgroup`,
  `PaperLib.LieAlgebra.exists_steinbergWeightComponent_eq_and_ne`: exact Levi right-coset and
  block-partition characterizations of Steinberg weight components and separation witness.
* `PaperLib.LieAlgebra.ParabolicDecomposition.finrank_bruhatFiberSubmodule_eq`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.fiberProductComponentDim_eq`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.bruhatOrbitDim_eq_of_maxCosetRep`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.fiberProductComponentDim_eq_sum`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.steinbergComponentDim_eq`,
  `PaperLib.LieAlgebra.ParabolicDecomposition.tangentDim_eq_componentDim_of_smooth_orbit`:
  equidimensional component dimension formulas and rank-nullity tangent smoothness criterion.
* `PaperLib.LieAlgebra.ParabolicDecomposition.isEquidimFlagBundle_of_lieEquiv`,
  `PaperLib.LieAlgebra.SpecialLinear.isEquidimFlagBundle_sl3Weyl`,
  `PaperLib.LieAlgebra.SpecialLinear.fiberProductComponentDim_sl3`,
  `PaperLib.LieAlgebra.SpecialLinear.steinbergComponentDim_sl3`,
  `PaperLib.LieAlgebra.SpecialLinear.not_isEquidimFlagBundle_sl3BotNil`,
  `PaperLib.LieAlgebra.SpecialLinear.exists_nontrivial_isEquidimFlagBundle_sl3`,
  `PaperLib.LieAlgebra.SpecialLinear.exists_not_isEquidimFlagBundle_sl3`: automorphism-conjugate
  flag bundles, concrete $\mathfrak{sl}_3$ Weyl flag bundle, exact component dimensions, and
  non-vacuity and non-tautology witnesses.

## References

* N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser, 2009.
  DOI: `10.1007/978-0-8176-4938-8`.
* R. Steinberg, *On the desingularization of the unipotent variety*, Inventiones mathematicae
  36 (1976), 209--224. DOI: `10.1007/bf01390010`.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972.
  DOI: `10.1007/978-1-4612-6398-2`.
-/

public section

namespace PaperLib.Equiv.Perm

section BlockStabilizer
variable {ι B : Type*}

/-- The block stabilizer subgroup $W_\beta = \{u \in \mathrm{Perm}(\iota) \mid
\forall x,\; \beta(u(x)) = \beta(x)\} \le \mathrm{Perm}(\iota)$ of a block partition map
$\beta : \iota \to B$. -/
@[expose] def blockStabilizerSubgroup (blockOf : ι → B) : Subgroup (Equiv.Perm ι) where
  carrier := {u : Equiv.Perm ι | ∀ x : ι, blockOf (u x) = blockOf x}
  mul_mem' {_ v} hu hv x := (hu (v x)).trans (hv x)
  one_mem' _ := rfl
  inv_mem' {u} hu x := (hu (u.symm x)).symm.trans (congrArg blockOf (u.apply_symm_apply x))

/-- Definitional carrier set of `PaperLib.Equiv.Perm.blockStabilizerSubgroup`. -/
lemma blockStabilizerSubgroup_def (blockOf : ι → B) :
    (blockStabilizerSubgroup blockOf : Set (Equiv.Perm ι)) =
      {u : Equiv.Perm ι | ∀ x : ι, blockOf (u x) = blockOf x} := rfl

/-- Membership characterization for `PaperLib.Equiv.Perm.blockStabilizerSubgroup`. -/
@[grind =] lemma mem_blockStabilizerSubgroup_iff {blockOf : ι → B} {u : Equiv.Perm ι} :
    u ∈ blockStabilizerSubgroup blockOf ↔ ∀ x : ι, blockOf (u x) = blockOf x := Iff.rfl

/-- Right-coset equality $W_{L_P} w_1 = W_{L_P} w_2$ in $\mathrm{Perm}(\iota)$ holds if and only if
$w_2 w_1^{-1} \in W_{L_P}$. -/
theorem mul_inv_mem_iff_rightCoset_eq (WL : Subgroup (Equiv.Perm ι)) (w₁ w₂ : Equiv.Perm ι) :
    w₂ * w₁⁻¹ ∈ WL ↔
      ({u * w₁ | u ∈ WL} : Set (Equiv.Perm ι)) = {u * w₂ | u ∈ WL} := by
  constructor
  · intro h
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u * (w₂ * w₁⁻¹)⁻¹, WL.mul_mem hu (WL.inv_mem h), ?_⟩
      group
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u * (w₂ * w₁⁻¹), WL.mul_mem hu h, ?_⟩
      group
  · intro hEq
    have hw₂ : w₂ ∈ ({u * w₂ | u ∈ WL} : Set (Equiv.Perm ι)) := ⟨1, WL.one_mem, one_mul w₂⟩
    rw [← hEq] at hw₂
    rcases hw₂ with ⟨u, hu, huw⟩
    have hmul : w₂ * w₁⁻¹ = u := by rw [← huw, mul_inv_cancel_right]
    exact hmul ▸ hu
end BlockStabilizer
end PaperLib.Equiv.Perm

namespace PaperLib.LieAlgebra

section IncidenceLocus
variable {FlagP LieG SP : Type*} [SetLike SP LieG]

/-- The parabolic Grothendieck--Springer incidence locus
$\widetilde{\mathfrak{g}}_P = \{(x_P, \psi) \in \mathcal{F}_P \times \mathfrak{g} \mid
\psi \in \mathfrak{r}_P(x_P)\}$ associated to a fiberwise `SetLike` assignment
$\mathfrak{r}_P : \mathcal{F}_P \to \mathcal{S}_P$. -/
@[expose] def parabolicGrothendieckSpringer (radP : FlagP → SP) : Set (FlagP × LieG) :=
  {p : FlagP × LieG | p.2 ∈ radP p.1}

/-- Definitional set formula for `PaperLib.LieAlgebra.parabolicGrothendieckSpringer`. -/
lemma parabolicGrothendieckSpringer_def (radP : FlagP → SP) :
    parabolicGrothendieckSpringer radP = {p : FlagP × LieG | p.2 ∈ radP p.1} := rfl

/-- Membership characterization for `PaperLib.LieAlgebra.parabolicGrothendieckSpringer`. -/
@[simp, grind =]
lemma mem_parabolicGrothendieckSpringer_iff {radP : FlagP → SP} {p : FlagP × LieG} :
    p ∈ parabolicGrothendieckSpringer radP ↔ p.2 ∈ radP p.1 := Iff.rfl

/-- The canonical Lie algebra projection $q_P : \widetilde{\mathfrak{g}}_P \to \mathfrak{g}$
sending $(x_P, \psi) \mapsto \psi$. -/
@[expose] def parabolicGrothendieckSpringerLieProj {radP : FlagP → SP}
    (p : parabolicGrothendieckSpringer radP) : LieG := p.1.2

/-- Definitional function formula for
`PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj`. -/
lemma parabolicGrothendieckSpringerLieProj_def (radP : FlagP → SP) :
    parabolicGrothendieckSpringerLieProj (radP := radP) = fun p ↦ p.1.2 := rfl

/-- Evaluation of `PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj` on a point $p$. -/
@[simp, grind =] lemma parabolicGrothendieckSpringerLieProj_apply {radP : FlagP → SP}
    (p : parabolicGrothendieckSpringer radP) :
    parabolicGrothendieckSpringerLieProj p = p.1.2 := rfl

/-- The canonical flag projection $\pi_P : \widetilde{\mathfrak{g}}_P \to \mathcal{F}_P$
sending $(x_P, \psi) \mapsto x_P$. -/
@[expose] def parabolicGrothendieckSpringerFlagProj {radP : FlagP → SP}
    (p : parabolicGrothendieckSpringer radP) : FlagP := p.1.1

/-- Definitional function formula for
`PaperLib.LieAlgebra.parabolicGrothendieckSpringerFlagProj`. -/
lemma parabolicGrothendieckSpringerFlagProj_def (radP : FlagP → SP) :
    parabolicGrothendieckSpringerFlagProj (radP := radP) = fun p ↦ p.1.1 := rfl

/-- Evaluation of `PaperLib.LieAlgebra.parabolicGrothendieckSpringerFlagProj` on a point $p$. -/
@[simp, grind =] lemma parabolicGrothendieckSpringerFlagProj_apply {radP : FlagP → SP}
    (p : parabolicGrothendieckSpringer radP) :
    parabolicGrothendieckSpringerFlagProj p = p.1.1 := rfl

/-- Every point $p \in \widetilde{\mathfrak{g}}_P$ satisfies
$q_P(p) \in \mathfrak{r}_P(\pi_P(p))$. -/
theorem parabolicGrothendieckSpringerLieProj_mem_radP {radP : FlagP → SP}
    (p : parabolicGrothendieckSpringer radP) :
    parabolicGrothendieckSpringerLieProj p ∈ radP (parabolicGrothendieckSpringerFlagProj p) := p.2
end IncidenceLocus
section FiberProduct
variable {FlagB FlagP LieG SB SP : Type*} [SetLike SB LieG] [SetLike SP LieG]

/-- The parabolic Grothendieck--Springer fiber product
$X_{P,B}(\mathfrak{b}, \mathfrak{r}_P) = \{(x_B, x_P, \psi) \in
\mathcal{F}_B \times \mathcal{F}_P \times \mathfrak{g} \mid
\psi \in \mathfrak{b}(x_B) \wedge \psi \in \mathfrak{r}_P(x_P)\}$ for `SetLike` assignments
$\mathfrak{b} : \mathcal{F}_B \to \mathcal{S}_B$ and
$\mathfrak{r}_P : \mathcal{F}_P \to \mathcal{S}_P$. -/
@[expose] def parabolicFiberProduct (radB : FlagB → SB) (radP : FlagP → SP) :
    Set (FlagB × FlagP × LieG) :=
  {q : FlagB × FlagP × LieG | q.2.2 ∈ radB q.1 ∧ q.2.2 ∈ radP q.2.1}

/-- Definitional set formula for `PaperLib.LieAlgebra.parabolicFiberProduct`. -/
lemma parabolicFiberProduct_def (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProduct radB radP =
      {q : FlagB × FlagP × LieG | q.2.2 ∈ radB q.1 ∧ q.2.2 ∈ radP q.2.1} := rfl

/-- Membership characterization for `PaperLib.LieAlgebra.parabolicFiberProduct`. -/
@[simp, grind =] lemma mem_parabolicFiberProduct_iff {radB : FlagB → SB} {radP : FlagP → SP}
    {q : FlagB × FlagP × LieG} :
    q ∈ parabolicFiberProduct radB radP ↔ q.2.2 ∈ radB q.1 ∧ q.2.2 ∈ radP q.2.1 := Iff.rfl

/-- The canonical Borel flag projection $p_B : X_{P,B} \to \mathcal{F}_B$ sending
$(x_B, x_P, \psi) \mapsto x_B$. -/
@[expose] def parabolicFiberProductBorelProj {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) : FlagB := q.1.1

/-- Definitional function formula for `PaperLib.LieAlgebra.parabolicFiberProductBorelProj`. -/
lemma parabolicFiberProductBorelProj_def (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProductBorelProj (radB := radB) (radP := radP) = fun q ↦ q.1.1 := rfl

/-- Evaluation of `PaperLib.LieAlgebra.parabolicFiberProductBorelProj` on a point $q$. -/
@[simp, grind =] lemma parabolicFiberProductBorelProj_apply {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    parabolicFiberProductBorelProj q = q.1.1 := rfl

/-- The canonical parabolic flag projection $p_P : X_{P,B} \to \mathcal{F}_P$ sending
$(x_B, x_P, \psi) \mapsto x_P$. -/
@[expose] def parabolicFiberProductParabolicProj {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) : FlagP := q.1.2.1

/-- Definitional function formula for `PaperLib.LieAlgebra.parabolicFiberProductParabolicProj`. -/
lemma parabolicFiberProductParabolicProj_def (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProductParabolicProj (radB := radB) (radP := radP) = fun q ↦ q.1.2.1 := rfl

/-- Evaluation of `PaperLib.LieAlgebra.parabolicFiberProductParabolicProj` on a point $q$. -/
@[simp, grind =]
lemma parabolicFiberProductParabolicProj_apply {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    parabolicFiberProductParabolicProj q = q.1.2.1 := rfl

/-- The canonical Lie algebra projection $q_{P,B} : X_{P,B} \to \mathfrak{g}$ sending
$(x_B, x_P, \psi) \mapsto \psi$. -/
@[expose] def parabolicFiberProductLieProj {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) : LieG := q.1.2.2

/-- Definitional function formula for `PaperLib.LieAlgebra.parabolicFiberProductLieProj`. -/
lemma parabolicFiberProductLieProj_def (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProductLieProj (radB := radB) (radP := radP) = fun q ↦ q.1.2.2 := rfl

/-- Evaluation of `PaperLib.LieAlgebra.parabolicFiberProductLieProj` on a point $q$. -/
@[simp, grind =] lemma parabolicFiberProductLieProj_apply {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    parabolicFiberProductLieProj q = q.1.2.2 := rfl

/-- The first factor projection $\mathrm{pr}_B : X_{P,B} \to \widetilde{\mathfrak{g}}_B$
sending $(x_B, x_P, \psi) \mapsto (x_B, \psi)$. -/
@[expose] def parabolicFiberProductToBorelResolution {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) : parabolicGrothendieckSpringer radB :=
  ⟨(q.1.1, q.1.2.2), q.2.1⟩

/-- Definitional function formula for
`PaperLib.LieAlgebra.parabolicFiberProductToBorelResolution`. -/
lemma parabolicFiberProductToBorelResolution_def (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProductToBorelResolution (radB := radB) (radP := radP) =
      fun q ↦ ⟨(q.1.1, q.1.2.2), q.2.1⟩ := rfl

/-- Underlying pair of `PaperLib.LieAlgebra.parabolicFiberProductToBorelResolution q`. -/
@[simp, grind =]
lemma parabolicFiberProductToBorelResolution_coe {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    (parabolicFiberProductToBorelResolution q : FlagB × LieG) = (q.1.1, q.1.2.2) := rfl

/-- The second factor projection $\mathrm{pr}_P : X_{P,B} \to \widetilde{\mathfrak{g}}_P$
sending $(x_B, x_P, \psi) \mapsto (x_P, \psi)$. -/
@[expose] def parabolicFiberProductToParabolicResolution {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) : parabolicGrothendieckSpringer radP :=
  ⟨(q.1.2.1, q.1.2.2), q.2.2⟩

/-- Definitional function formula for
`PaperLib.LieAlgebra.parabolicFiberProductToParabolicResolution`. -/
lemma parabolicFiberProductToParabolicResolution_def (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProductToParabolicResolution (radB := radB) (radP := radP) =
      fun q ↦ ⟨(q.1.2.1, q.1.2.2), q.2.2⟩ := rfl

/-- Underlying pair of `PaperLib.LieAlgebra.parabolicFiberProductToParabolicResolution q`. -/
@[simp, grind =]
lemma parabolicFiberProductToParabolicResolution_coe {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    (parabolicFiberProductToParabolicResolution q : FlagP × LieG) = (q.1.2.1, q.1.2.2) := rfl

/-- Commutativity of the fiber product diagram on the Borel factor:
$q_B(\mathrm{pr}_B(q)) = q_{P,B}(q)$. -/
theorem parabolicGrothendieckSpringerLieProj_comp_toBorelResolution
    {radB : FlagB → SB} {radP : FlagP → SP} (q : parabolicFiberProduct radB radP) :
    parabolicGrothendieckSpringerLieProj (parabolicFiberProductToBorelResolution q) =
      parabolicFiberProductLieProj q := rfl

/-- Commutativity of the fiber product diagram on the parabolic factor:
$q_P(\mathrm{pr}_P(q)) = q_{P,B}(q)$. -/
theorem parabolicGrothendieckSpringerLieProj_comp_toParabolicResolution
    {radB : FlagB → SB} {radP : FlagP → SP} (q : parabolicFiberProduct radB radP) :
    parabolicGrothendieckSpringerLieProj (parabolicFiberProductToParabolicResolution q) =
      parabolicFiberProductLieProj q := rfl

/-- Canonical bijection identifying $X_{P,B}(\mathfrak{b}, \mathfrak{r}_P)$ with the categorical
pullback $\{(p_1, p_2) \in \widetilde{\mathfrak{g}}_B \times \widetilde{\mathfrak{g}}_P \mid
q_B(p_1) = q_P(p_2)\}$ along the Lie algebra projections (where $(p_1 : \mathcal{F}_B \times
\mathfrak{g}).2 = (p_2 : \mathcal{F}_P \times \mathfrak{g}).2$ is definitionally
$q_B(p_1) = q_P(p_2)$). -/
@[expose] def parabolicFiberProductEquivPullback (radB : FlagB → SB) (radP : FlagP → SP) :
    parabolicFiberProduct radB radP ≃
      {pair : parabolicGrothendieckSpringer radB × parabolicGrothendieckSpringer radP //
        (pair.1 : FlagB × LieG).2 = (pair.2 : FlagP × LieG).2} where
  toFun q := ⟨(parabolicFiberProductToBorelResolution q,
    parabolicFiberProductToParabolicResolution q), rfl⟩
  invFun pair := ⟨(pair.1.1.1.1, pair.1.2.1.1, pair.1.1.1.2), ⟨pair.1.1.2, by
    have hEq : pair.1.1.1.2 = pair.1.2.1.2 := pair.2
    exact hEq.symm ▸ pair.1.2.2⟩⟩
  left_inv q := by rcases q with ⟨⟨xB, xP, psi⟩, hq⟩; rfl
  right_inv pair := by
    rcases pair with ⟨⟨⟨⟨xB, psi₁⟩, h₁⟩, ⟨⟨xP, psi₂⟩, h₂⟩⟩, hEq⟩
    change psi₁ = psi₂ at hEq
    subst hEq; rfl

/-- Definitional pair formula for `PaperLib.LieAlgebra.parabolicFiberProductEquivPullback`. -/
lemma parabolicFiberProductEquivPullback_def (radB : FlagB → SB) (radP : FlagP → SP)
    (q : parabolicFiberProduct radB radP) :
    (parabolicFiberProductEquivPullback radB radP q).1 =
      (parabolicFiberProductToBorelResolution q,
        parabolicFiberProductToParabolicResolution q) := rfl

/-- First component of `PaperLib.LieAlgebra.parabolicFiberProductEquivPullback`. -/
@[simp, grind =]
lemma parabolicFiberProductEquivPullback_apply_fst {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    ((parabolicFiberProductEquivPullback radB radP q).1.1 : parabolicGrothendieckSpringer radB) =
      parabolicFiberProductToBorelResolution q := rfl

/-- Second component of `PaperLib.LieAlgebra.parabolicFiberProductEquivPullback`. -/
@[simp, grind =]
lemma parabolicFiberProductEquivPullback_apply_snd {radB : FlagB → SB} {radP : FlagP → SP}
    (q : parabolicFiberProduct radB radP) :
    ((parabolicFiberProductEquivPullback radB radP q).1.2 : parabolicGrothendieckSpringer radP) =
      parabolicFiberProductToParabolicResolution q := rfl

/-- Underlying triple of
`(PaperLib.LieAlgebra.parabolicFiberProductEquivPullback radB radP).symm pair`. -/
@[simp, grind =]
lemma parabolicFiberProductEquivPullback_symm_coe {radB : FlagB → SB} {radP : FlagP → SP}
    (pair : {pair : parabolicGrothendieckSpringer radB × parabolicGrothendieckSpringer radP //
      (pair.1 : FlagB × LieG).2 = (pair.2 : FlagP × LieG).2}) :
    ((parabolicFiberProductEquivPullback radB radP).symm pair : FlagB × FlagP × LieG) =
      (pair.1.1.1.1, pair.1.2.1.1, pair.1.1.1.2) := rfl

/-- The parabolic Steinberg locus
$Z_P(\mathfrak{n}, \mathfrak{n}_P) := X_{P,B}(\mathfrak{n}, \mathfrak{n}_P)$ associated to
`SetLike` nilpotent radical assignments $\mathfrak{n}$ and $\mathfrak{n}_P$. -/
@[expose] def parabolicSteinbergLocus (nilB : FlagB → SB) (nilP : FlagP → SP) :
    Set (FlagB × FlagP × LieG) :=
  parabolicFiberProduct nilB nilP

/-- Definitional equality identifying `parabolicSteinbergLocus` with `parabolicFiberProduct`. -/
lemma parabolicSteinbergLocus_def (nilB : FlagB → SB) (nilP : FlagP → SP) :
    parabolicSteinbergLocus nilB nilP = parabolicFiberProduct nilB nilP := rfl

/-- Membership characterization for `PaperLib.LieAlgebra.parabolicSteinbergLocus`. -/
@[simp, grind =] lemma mem_parabolicSteinbergLocus_iff {nilB : FlagB → SB} {nilP : FlagP → SP}
    {q : FlagB × FlagP × LieG} :
    q ∈ parabolicSteinbergLocus nilB nilP ↔ q.2.2 ∈ nilB q.1 ∧ q.2.2 ∈ nilP q.2.1 := Iff.rfl
end FiberProduct
section ContainmentAndZero

/-- If $\mathfrak{n}(x_B) \subseteq \mathfrak{b}(x_B)$ for all $x_B$ and
$\mathfrak{n}_P(x_P) \subseteq \mathfrak{r}_P(x_P)$ for all $x_P$, then
$Z_P(\mathfrak{n}, \mathfrak{n}_P) \subseteq X_{P,B}(\mathfrak{b}, \mathfrak{r}_P)$. -/
theorem parabolicSteinbergLocus_subset_parabolicFiberProduct
    {FlagB FlagP LieG SB₁ SB₂ SP₁ SP₂ : Type*}
    [SetLike SB₁ LieG] [SetLike SB₂ LieG] [SetLike SP₁ LieG] [SetLike SP₂ LieG]
    {nilB : FlagB → SB₁} {radB : FlagB → SB₂} {nilP : FlagP → SP₁} {radP : FlagP → SP₂}
    (hB : ∀ x, (nilB x : Set LieG) ⊆ radB x) (hP : ∀ y, (nilP y : Set LieG) ⊆ radP y) :
    parabolicSteinbergLocus nilB nilP ⊆ parabolicFiberProduct radB radP :=
  fun q hq ↦ ⟨hB q.1 hq.1, hP q.2.1 hq.2⟩

/-- If $0 \in \mathfrak{n}(x_B)$ and $0 \in \mathfrak{n}_P(x_P)$, then $(x_B, x_P, 0)$ lies in
$Z_P(\mathfrak{n}, \mathfrak{n}_P)$. -/
theorem zero_mem_parabolicSteinbergLocus {FlagB FlagP LieG SB SP : Type*}
    [Zero LieG] [SetLike SB LieG] [SetLike SP LieG]
    {nilB : FlagB → SB} {nilP : FlagP → SP} {xB : FlagB} {xP : FlagP}
    (hB : (0 : LieG) ∈ nilB xB) (hP : (0 : LieG) ∈ nilP xP) :
    (xB, xP, (0 : LieG)) ∈ parabolicSteinbergLocus nilB nilP := ⟨hB, hP⟩

/-- For any `ZeroMemClass` subobject families $\mathfrak{n}$ and $\mathfrak{n}_P$, every
zero-section triple $(x_B, x_P, 0)$ lies in $Z_P(\mathfrak{n}, \mathfrak{n}_P)$. -/
theorem zero_mem_parabolicSteinbergLocus_of_zeroMemClass {FlagB FlagP LieG SB SP : Type*}
    [Zero LieG] [SetLike SB LieG] [ZeroMemClass SB LieG] [SetLike SP LieG] [ZeroMemClass SP LieG]
    (nilB : FlagB → SB) (nilP : FlagP → SP) (xB : FlagB) (xP : FlagP) :
    (xB, xP, (0 : LieG)) ∈ parabolicSteinbergLocus nilB nilP :=
  zero_mem_parabolicSteinbergLocus (zero_mem (nilB xB)) (zero_mem (nilP xP))
end ContainmentAndZero
section FiberSubmodule
variable {R FlagB FlagP M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The intersection fiber $R$-submodule $\mathfrak{b}(x_B) \cap \mathfrak{r}_P(x_P) \le M$ of
`parabolicFiberProduct` over $(x_B, x_P)$ for $R$-submodule assignments. -/
@[expose] def parabolicFiberProductSubmodule (radBSub : FlagB → Submodule R M)
    (radPSub : FlagP → Submodule R M) (xB : FlagB) (xP : FlagP) : Submodule R M :=
  radBSub xB ⊓ radPSub xP

/-- Definitional intersection formula for `PaperLib.LieAlgebra.parabolicFiberProductSubmodule`. -/
lemma parabolicFiberProductSubmodule_def (radBSub : FlagB → Submodule R M)
    (radPSub : FlagP → Submodule R M) (xB : FlagB) (xP : FlagP) :
    parabolicFiberProductSubmodule radBSub radPSub xB xP = radBSub xB ⊓ radPSub xP := rfl

/-- Membership characterization for `PaperLib.LieAlgebra.parabolicFiberProductSubmodule`. -/
@[simp, grind =] lemma mem_parabolicFiberProductSubmodule_iff {radBSub : FlagB → Submodule R M}
    {radPSub : FlagP → Submodule R M} {xB : FlagB} {xP : FlagP} {psi : M} :
    psi ∈ parabolicFiberProductSubmodule radBSub radPSub xB xP ↔
      psi ∈ radBSub xB ∧ psi ∈ radPSub xP := Iff.rfl

/-- For $R$-submodule assignments $\mathfrak{b}, \mathfrak{r}_P$, $(x_B, x_P, \psi) \in X_{P,B}$
holds if and only if $\psi \in \mathfrak{b}(x_B) \cap \mathfrak{r}_P(x_P)$. -/
theorem mem_parabolicFiberProduct_submodule_iff (radBSub : FlagB → Submodule R M)
    (radPSub : FlagP → Submodule R M) (xB : FlagB) (xP : FlagP) (psi : M) :
    (xB, xP, psi) ∈ parabolicFiberProduct radBSub radPSub ↔
      psi ∈ parabolicFiberProductSubmodule radBSub radPSub xB xP := Iff.rfl
end FiberSubmodule
section FiberLieSubalgebra
variable {R FlagB FlagP L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The intersection fiber Lie subalgebra $\mathfrak{b}(x_B) \cap \mathfrak{r}_P(x_P) \le L$ of
`parabolicFiberProduct` over $(x_B, x_P)$ for Lie subalgebra assignments. -/
@[expose] def parabolicFiberProductLieSubalgebra (borelAt : FlagB → LieSubalgebra R L)
    (radPAt : FlagP → LieSubalgebra R L) (xB : FlagB) (xP : FlagP) : LieSubalgebra R L :=
  borelAt xB ⊓ radPAt xP

/-- Definitional intersection formula for
`PaperLib.LieAlgebra.parabolicFiberProductLieSubalgebra`. -/
lemma parabolicFiberProductLieSubalgebra_def (borelAt : FlagB → LieSubalgebra R L)
    (radPAt : FlagP → LieSubalgebra R L) (xB : FlagB) (xP : FlagP) :
    parabolicFiberProductLieSubalgebra borelAt radPAt xB xP = borelAt xB ⊓ radPAt xP := rfl

/-- Membership characterization for `PaperLib.LieAlgebra.parabolicFiberProductLieSubalgebra`. -/
@[simp, grind =]
lemma mem_parabolicFiberProductLieSubalgebra_iff {borelAt : FlagB → LieSubalgebra R L}
    {radPAt : FlagP → LieSubalgebra R L} {xB : FlagB} {xP : FlagP} {psi : L} :
    psi ∈ parabolicFiberProductLieSubalgebra borelAt radPAt xB xP ↔
      psi ∈ borelAt xB ∧ psi ∈ radPAt xP := Iff.rfl

/-- For Lie subalgebra assignments $\mathfrak{b}, \mathfrak{r}_P$, $(x_B, x_P, \psi) \in X_{P,B}$
holds if and only if $\psi \in \mathfrak{b}(x_B) \cap \mathfrak{r}_P(x_P)$. -/
theorem mem_parabolicFiberProduct_lieSubalgebra_iff (borelAt : FlagB → LieSubalgebra R L)
    (radPAt : FlagP → LieSubalgebra R L) (xB : FlagB) (xP : FlagP) (psi : L) :
    (xB, xP, psi) ∈ parabolicFiberProduct borelAt radPAt ↔
      psi ∈ parabolicFiberProductLieSubalgebra borelAt radPAt xB xP := Iff.rfl
end FiberLieSubalgebra
section SteinbergWeightComponents

/-- The $w$-Steinberg weight component
$\mathscr{T}_w(\mathfrak{z}_{L_P}) = \{(\psi_B, \psi_P) \in (\iota \to E) \times (\iota \to E) \mid
\psi_P \in \mathfrak{z}_{L_P} \wedge \forall x,\; \psi_B(x) = \psi_P(w(x))\}$ for a Levi center
subset $\mathfrak{z}_{L_P} \subseteq (\iota \to E)$ and permutation $w \in \mathrm{Perm}(\iota)$. -/
@[expose] def steinbergWeightComponent {ι E : Type*} (zCenter : Set (ι → E))
    (w : Equiv.Perm ι) : Set ((ι → E) × (ι → E)) :=
  {p : (ι → E) × (ι → E) | p.2 ∈ zCenter ∧ ∀ x : ι, p.1 x = p.2 (w x)}

/-- Definitional set formula for `PaperLib.LieAlgebra.steinbergWeightComponent`. -/
lemma steinbergWeightComponent_def {ι E : Type*} (zCenter : Set (ι → E)) (w : Equiv.Perm ι) :
    steinbergWeightComponent zCenter w =
      {p : (ι → E) × (ι → E) | p.2 ∈ zCenter ∧ ∀ x : ι, p.1 x = p.2 (w x)} := rfl

/-- Membership characterization for `PaperLib.LieAlgebra.steinbergWeightComponent`. -/
@[grind =] lemma mem_steinbergWeightComponent_iff {ι E : Type*} {zCenter : Set (ι → E)}
    {w : Equiv.Perm ι} {p : (ι → E) × (ι → E)} :
    p ∈ steinbergWeightComponent zCenter w ↔ p.2 ∈ zCenter ∧ ∀ x : ι, p.1 x = p.2 (w x) := Iff.rfl

/-- Compatibility of weight projections: if $\kappa_P(q) \in \mathfrak{z}_{L_P}$ and
$\kappa_P(q)(x) = \kappa_B(q)(w^{-1}(x))$ for all $x \in \iota$, then
$(\kappa_B(q), \kappa_P(q)) \in \mathscr{T}_w(\mathfrak{z}_{L_P})$. -/
theorem mem_steinbergWeightComponent_of_kappa_eq {ι E Xw : Type*}
    (zCenter : Set (ι → E)) (w : Equiv.Perm ι)
    (kappaB kappaP : Xw → ι → E) (q : Xw) (hz : kappaP q ∈ zCenter)
    (hkappa : ∀ x : ι, kappaP q x = kappaB q (w.symm x)) :
    (kappaB q, kappaP q) ∈ steinbergWeightComponent zCenter w :=
  ⟨hz, fun x ↦ by
    have h := hkappa (w x)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm⟩

/-- If every $u \in W_{L_P}$ fixes every $z \in \mathfrak{z}_{L_P}$ pointwise and
$w_2 w_1^{-1} \in W_{L_P}$, then
$\mathscr{T}_{w_1}(\mathfrak{z}_{L_P}) = \mathscr{T}_{w_2}(\mathfrak{z}_{L_P})$. -/
theorem steinbergWeightComponent_eq_of_mul_inv_mem {ι E : Type*}
    {WL : Subgroup (Equiv.Perm ι)} {zCenter : Set (ι → E)} {w₁ w₂ : Equiv.Perm ι}
    (hfix : ∀ u ∈ WL, ∀ z ∈ zCenter, ∀ x : ι, z (u x) = z x)
    (hmem : w₂ * w₁⁻¹ ∈ WL) :
    steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂ := by
  ext ⟨psiB, psiP⟩
  simp only [mem_steinbergWeightComponent_iff]
  refine ⟨fun ⟨hz, hpsi⟩ ↦ ⟨hz, fun x ↦ ?_⟩, fun ⟨hz, hpsi⟩ ↦ ⟨hz, fun x ↦ ?_⟩⟩
  · rw [hpsi x]
    simpa [Equiv.Perm.mul_apply] using (hfix (w₂ * w₁⁻¹) hmem psiP hz (w₁ x)).symm
  · rw [hpsi x]
    simpa [Equiv.Perm.mul_apply] using hfix (w₂ * w₁⁻¹) hmem psiP hz (w₁ x)

/-- If $\mathscr{T}_{w_1}(\mathfrak{z}_{L_P}) = \mathscr{T}_{w_2}(\mathfrak{z}_{L_P})$ and
$\mathfrak{z}_{L_P}$ contains a $W_{L_P}$-regular element $z$, then
$w_2 w_1^{-1} \in W_{L_P}$. -/
theorem steinbergWeightComponent_eq_imp_mul_inv_mem {ι E : Type*}
    {WL : Subgroup (Equiv.Perm ι)} {zCenter : Set (ι → E)} {w₁ w₂ : Equiv.Perm ι}
    (hTw : steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂)
    {z : ι → E} (hz : z ∈ zCenter)
    (hreg : ∀ u : Equiv.Perm ι, (∀ x : ι, z (u x) = z x) → u ∈ WL) :
    w₂ * w₁⁻¹ ∈ WL := by
  have hmem₁ : (fun x ↦ z (w₁ x), z) ∈ steinbergWeightComponent zCenter w₁ := ⟨hz, fun _ ↦ rfl⟩
  rw [hTw, mem_steinbergWeightComponent_iff] at hmem₁
  apply hreg
  intro x
  have h1 := hmem₁.2 (w₁.symm x)
  simp only [Equiv.apply_symm_apply] at h1
  exact h1.symm

/-- Exact Levi subgroup characterization of Steinberg weight components: when $W_{L_P}$ fixes
$\mathfrak{z}_{L_P}$ pointwise and $\mathfrak{z}_{L_P}$ contains a $W_{L_P}$-regular element,
$\mathscr{T}_{w_1}(\mathfrak{z}_{L_P}) = \mathscr{T}_{w_2}(\mathfrak{z}_{L_P}) \iff
w_2 w_1^{-1} \in W_{L_P}$. -/
theorem steinbergWeightComponent_eq_iff_mul_inv_mem {ι E : Type*}
    {WL : Subgroup (Equiv.Perm ι)} {zCenter : Set (ι → E)} {w₁ w₂ : Equiv.Perm ι}
    (hfix : ∀ u ∈ WL, ∀ z ∈ zCenter, ∀ x : ι, z (u x) = z x)
    {z₀ : ι → E} (hz₀ : z₀ ∈ zCenter)
    (hreg : ∀ u : Equiv.Perm ι, (∀ x : ι, z₀ (u x) = z₀ x) → u ∈ WL) :
    steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂ ↔
      w₂ * w₁⁻¹ ∈ WL :=
  ⟨fun hTw ↦ steinbergWeightComponent_eq_imp_mul_inv_mem hTw hz₀ hreg,
    steinbergWeightComponent_eq_of_mul_inv_mem hfix⟩

/-- Exact Levi right-coset characterization of Steinberg weight components: when $W_{L_P}$ fixes
$\mathfrak{z}_{L_P}$ pointwise and $\mathfrak{z}_{L_P}$ contains a $W_{L_P}$-regular element,
$\mathscr{T}_{w_1}(\mathfrak{z}_{L_P}) = \mathscr{T}_{w_2}(\mathfrak{z}_{L_P}) \iff
W_{L_P} w_1 = W_{L_P} w_2$. -/
theorem steinbergWeightComponent_eq_iff_rightCoset_eq {ι E : Type*}
    {WL : Subgroup (Equiv.Perm ι)} {zCenter : Set (ι → E)} {w₁ w₂ : Equiv.Perm ι}
    (hfix : ∀ u ∈ WL, ∀ z ∈ zCenter, ∀ x : ι, z (u x) = z x)
    {z₀ : ι → E} (hz₀ : z₀ ∈ zCenter)
    (hreg : ∀ u : Equiv.Perm ι, (∀ x : ι, z₀ (u x) = z₀ x) → u ∈ WL) :
    steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂ ↔
      ({u * w₁ | u ∈ WL} : Set (Equiv.Perm ι)) = {u * w₂ | u ∈ WL} :=
  (steinbergWeightComponent_eq_iff_mul_inv_mem hfix hz₀ hreg).trans
    (PaperLib.Equiv.Perm.mul_inv_mem_iff_rightCoset_eq WL w₁ w₂)

/-- Block-stabilizer uniqueness of Steinberg weight components for a block partition
$\beta : \iota \to B$ when $z \in \mathfrak{z}_{L_P}$ separates $\beta$-blocks. -/
theorem steinbergWeightComponent_eq_imp_mem_blockStabilizerSubgroup {ι E B : Type*}
    {blockOf : ι → B} {zCenter : Set (ι → E)} {w₁ w₂ : Equiv.Perm ι}
    (hTw : steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂)
    {z : ι → E} (hz : z ∈ zCenter)
    (hreg : ∀ x y : ι, z x = z y ↔ blockOf x = blockOf y) :
    w₂ * w₁⁻¹ ∈ PaperLib.Equiv.Perm.blockStabilizerSubgroup blockOf :=
  steinbergWeightComponent_eq_imp_mul_inv_mem hTw hz fun u hu x ↦ (hreg (u x) x).mp (hu x)

/-- Exact block-partition characterization of Steinberg weight components: if every
$z \in \mathfrak{z}_{L_P}$ is constant on $\beta$-fibers and some $z_0 \in \mathfrak{z}_{L_P}$
separates $\beta$-blocks, then
$\mathscr{T}_{w_1}(\mathfrak{z}_{L_P}) = \mathscr{T}_{w_2}(\mathfrak{z}_{L_P}) \iff
w_2 w_1^{-1} \in W_\beta$. -/
theorem steinbergWeightComponent_eq_iff_mem_blockStabilizerSubgroup {ι E B : Type*}
    {blockOf : ι → B} {zCenter : Set (ι → E)} {w₁ w₂ : Equiv.Perm ι}
    (hconst : ∀ z ∈ zCenter, ∀ x y : ι, blockOf x = blockOf y → z x = z y)
    {z₀ : ι → E} (hz₀ : z₀ ∈ zCenter)
    (hreg : ∀ x y : ι, z₀ x = z₀ y ↔ blockOf x = blockOf y) :
    steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂ ↔
      w₂ * w₁⁻¹ ∈ PaperLib.Equiv.Perm.blockStabilizerSubgroup blockOf :=
  steinbergWeightComponent_eq_iff_mul_inv_mem
    (fun u hu z hz x ↦ hconst z hz (u x) x (hu x))
    hz₀
    (fun u hu x ↦ (hreg (u x) x).mp (hu x))

/-- Non-vacuity and separation witness for `steinbergWeightComponent` on `Fin 3 → E` for any
nontrivial coefficient type $E$: the $(2, 1)$-block partition exhibits both distinct permutations
with coinciding Steinberg weight components and permutations with distinct Steinberg weight
components. -/
theorem exists_steinbergWeightComponent_eq_and_ne (E : Type*) [Nontrivial E] :
    ∃ (zCenter : Set (Fin 3 → E)) (w₁ w₂ w₃ : Equiv.Perm (Fin 3)),
      zCenter.Nonempty ∧ w₁ ≠ w₂ ∧
        steinbergWeightComponent zCenter w₁ = steinbergWeightComponent zCenter w₂ ∧
        steinbergWeightComponent zCenter w₁ ≠ steinbergWeightComponent zCenter w₃ := by
  obtain ⟨e₀, e₁, he⟩ := exists_pair_ne E
  let blockOf : Fin 3 → Bool := fun i ↦ decide (i = 2)
  let z₀ : Fin 3 → E := fun i ↦ if i = 2 then e₁ else e₀
  have hreg : ∀ x y : Fin 3, z₀ x = z₀ y ↔ blockOf x = blockOf y := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [z₀, blockOf, he, he.symm]
  have hconst : ∀ z ∈ ({z₀} : Set (Fin 3 → E)), ∀ x y : Fin 3,
      blockOf x = blockOf y → z x = z y := by
    intro z hz x y hxy; rw [Set.mem_singleton_iff.mp hz]; exact (hreg x y).mpr hxy
  refine ⟨{z₀}, 1, Equiv.swap 0 1, Equiv.swap 1 2, ⟨z₀, Set.mem_singleton z₀⟩, ?_, ?_, ?_⟩
  · intro h12; have h0 := Equiv.Perm.ext_iff.mp h12 0; simp at h0
  · rw [steinbergWeightComponent_eq_iff_mem_blockStabilizerSubgroup hconst
      (Set.mem_singleton z₀) hreg, inv_one, mul_one,
      PaperLib.Equiv.Perm.mem_blockStabilizerSubgroup_iff]
    intro x; fin_cases x <;> decide
  · rw [ne_eq, steinbergWeightComponent_eq_iff_mem_blockStabilizerSubgroup hconst
      (Set.mem_singleton z₀) hreg, inv_one, mul_one,
      PaperLib.Equiv.Perm.mem_blockStabilizerSubgroup_iff]
    intro hmem; have h1 := hmem 1; simp [blockOf] at h1
end SteinbergWeightComponents

namespace ParabolicDecomposition

section CommRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Bruhat fiber submodule $\mathfrak{f}_w(\mathfrak{n}_{P,w}^+) :=
\mathfrak{z}_{L_P} + \mathfrak{n}_{P,w}^+ \le L$ associated to a submodule
$\mathfrak{n}_{P,w}^+ \le L$. -/
@[expose] def bruhatFiberSubmodule (P : ParabolicDecomposition R L)
    (wBorelNilPSub : Submodule R L) : Submodule R L :=
  P.leviCenter.toSubmodule ⊔ wBorelNilPSub

/-- Definitional formula for `PaperLib.LieAlgebra.ParabolicDecomposition.bruhatFiberSubmodule`. -/
lemma bruhatFiberSubmodule_def (P : ParabolicDecomposition R L) (wBorelNilPSub : Submodule R L) :
    P.bruhatFiberSubmodule wBorelNilPSub = P.leviCenter.toSubmodule ⊔ wBorelNilPSub := rfl

/-- Membership characterization for
`PaperLib.LieAlgebra.ParabolicDecomposition.bruhatFiberSubmodule`. -/
@[simp, grind =] lemma mem_bruhatFiberSubmodule_iff {P : ParabolicDecomposition R L}
    {wBorelNilPSub : Submodule R L} {x : L} :
    x ∈ P.bruhatFiberSubmodule wBorelNilPSub ↔ x ∈ P.leviCenter.toSubmodule ⊔ wBorelNilPSub :=
  Iff.rfl

/-- Bruhat orbit dimension $\dim U_w(\mathfrak{n}_P^w) :=
(\mathrm{rk}_R L - \mathrm{rk}_R \mathfrak{b}) + \mathrm{rk}_R \mathfrak{n}_P^w$ in $\mathbb{N}$,
where `Module.finrank R` denotes finite free $R$-rank (zero when non-free or infinite-rank) and
subtraction in `ℕ` is truncated. -/
@[expose] noncomputable def bruhatOrbitDim (P : ParabolicDecomposition R L)
    (wOppNilPSub : Submodule R L) : ℕ :=
  Module.finrank R L - Module.finrank R P.borel + Module.finrank R wOppNilPSub

/-- Definitional function formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.bruhatOrbitDim`. -/
lemma bruhatOrbitDim_def (P : ParabolicDecomposition R L) :
    P.bruhatOrbitDim = fun wOppNilPSub : Submodule R L ↦
      Module.finrank R L - Module.finrank R P.borel + Module.finrank R wOppNilPSub := rfl

/-- Evaluation of `PaperLib.LieAlgebra.ParabolicDecomposition.bruhatOrbitDim` on a submodule. -/
@[simp, grind =]
lemma bruhatOrbitDim_apply (P : ParabolicDecomposition R L) (wOppNilPSub : Submodule R L) :
    P.bruhatOrbitDim wOppNilPSub =
      Module.finrank R L - Module.finrank R P.borel + Module.finrank R wOppNilPSub := rfl

/-- Vector bundle fiber dimension $\mathrm{rel\,dim}(V_w / U_w; \mathfrak{n}_P^w) :=
\mathrm{rk}_R \mathfrak{r}_P - \mathrm{rk}_R \mathfrak{n}_P^w$ in $\mathbb{N}$, where
`Module.finrank R` denotes finite free $R$-rank and subtraction in `ℕ` is truncated. -/
@[expose] noncomputable def vectorBundleFiberDim (P : ParabolicDecomposition R L)
    (wOppNilPSub : Submodule R L) : ℕ :=
  Module.finrank R P.solvableRadical - Module.finrank R wOppNilPSub

/-- Definitional function formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.vectorBundleFiberDim`. -/
lemma vectorBundleFiberDim_def (P : ParabolicDecomposition R L) :
    P.vectorBundleFiberDim = fun wOppNilPSub : Submodule R L ↦
      Module.finrank R P.solvableRadical - Module.finrank R wOppNilPSub := rfl

/-- Evaluation of `PaperLib.LieAlgebra.ParabolicDecomposition.vectorBundleFiberDim` on a
submodule. -/
@[simp, grind =]
lemma vectorBundleFiberDim_apply (P : ParabolicDecomposition R L) (wOppNilPSub : Submodule R L) :
    P.vectorBundleFiberDim wOppNilPSub =
      Module.finrank R P.solvableRadical - Module.finrank R wOppNilPSub := rfl

/-- Fiber product component dimension $\dim X_w(\mathfrak{n}_P^w) :=
\dim U_w(\mathfrak{n}_P^w) + \mathrm{rel\,dim}(V_w / U_w; \mathfrak{n}_P^w)$ in $\mathbb{N}$,
where `Module.finrank R` denotes finite free $R$-rank and subtraction in `ℕ` is truncated. -/
@[expose] noncomputable def fiberProductComponentDim (P : ParabolicDecomposition R L)
    (wOppNilPSub : Submodule R L) : ℕ :=
  P.bruhatOrbitDim wOppNilPSub + P.vectorBundleFiberDim wOppNilPSub

/-- Definitional function formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.fiberProductComponentDim`. -/
lemma fiberProductComponentDim_def (P : ParabolicDecomposition R L) :
    P.fiberProductComponentDim = fun wOppNilPSub : Submodule R L ↦
      P.bruhatOrbitDim wOppNilPSub + P.vectorBundleFiberDim wOppNilPSub := rfl

/-- Evaluation of `PaperLib.LieAlgebra.ParabolicDecomposition.fiberProductComponentDim` on a
submodule. -/
@[simp, grind =] lemma fiberProductComponentDim_apply (P : ParabolicDecomposition R L)
    (wOppNilPSub : Submodule R L) :
    P.fiberProductComponentDim wOppNilPSub =
      P.bruhatOrbitDim wOppNilPSub + P.vectorBundleFiberDim wOppNilPSub := rfl

/-- Steinberg component dimension $\dim Z_w :=
\mathrm{rk}_R \mathfrak{n} + \mathrm{rk}_R \mathfrak{n}_P$ in $\mathbb{N}$, where
`Module.finrank R` denotes finite free $R$-rank. -/
@[expose] noncomputable def steinbergComponentDim (P : ParabolicDecomposition R L) : ℕ :=
  Module.finrank R P.nilradical + Module.finrank R P.parabolicNilradical

/-- Definitional formula for
`PaperLib.LieAlgebra.ParabolicDecomposition.steinbergComponentDim`. -/
@[grind =] lemma steinbergComponentDim_def (P : ParabolicDecomposition R L) :
    P.steinbergComponentDim =
      Module.finrank R P.nilradical + Module.finrank R P.parabolicNilradical := rfl

/-- Any $R$-submodule $\mathfrak{n}_P^w \le \mathfrak{n}_P$ is disjoint from the Levi Borel
nilradical $\mathfrak{n}_{L_P}$. -/
theorem disjoint_leviNilradical_of_le (P : ParabolicDecomposition R L)
    {wOppNilPSub : Submodule R L} (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule) :
    Disjoint wOppNilPSub P.leviNilradical.toSubmodule :=
  P.disjoint_parabolicNilradical_leviNilradical.mono_left hw

/-- Equidimensional parabolic flag bundle modeled on $P$: families of Lie subalgebras
$\mathfrak{b}(\cdot), \mathfrak{n}(\cdot)$ on $\mathcal{F}_B$ and
$\mathfrak{r}_P(\cdot), \mathfrak{n}_P(\cdot)$ on $\mathcal{F}_P$ satisfying fiberwise inclusions
$\mathfrak{n}(x_B) \le \mathfrak{b}(x_B)$ and $\mathfrak{n}_P(x_P) \le \mathfrak{r}_P(x_P)$ and
matching finite free $R$-ranks (`Module.finrank R`) with $P$. -/
class IsEquidimFlagBundle {FlagB FlagP : Type*} (P : ParabolicDecomposition R L)
    (borelAt nilBAt : FlagB → LieSubalgebra R L)
    (radPAt nilPAt : FlagP → LieSubalgebra R L) : Prop where
  /-- Fiberwise Borel nilradical inclusion $\mathfrak{n}(x_B) \le \mathfrak{b}(x_B)$. -/
  nilB_le_borel : ∀ xB : FlagB, nilBAt xB ≤ borelAt xB
  /-- Constant Borel fiber rank $\mathrm{rk}_R \mathfrak{b}(x_B) = \mathrm{rk}_R \mathfrak{b}$. -/
  finrank_borel_eq : ∀ xB : FlagB, Module.finrank R (borelAt xB) = Module.finrank R P.borel
  /-- Constant Borel nilradical rank
  $\mathrm{rk}_R \mathfrak{n}(x_B) = \mathrm{rk}_R \mathfrak{n}$. -/
  finrank_nilB_eq : ∀ xB : FlagB, Module.finrank R (nilBAt xB) = Module.finrank R P.nilradical
  /-- Fiberwise parabolic nilradical inclusion
  $\mathfrak{n}_P(x_P) \le \mathfrak{r}_P(x_P)$. -/
  nilP_le_radP : ∀ xP : FlagP, nilPAt xP ≤ radPAt xP
  /-- Constant solvable radical rank
  $\mathrm{rk}_R \mathfrak{r}_P(x_P) = \mathrm{rk}_R \mathfrak{r}_P$. -/
  finrank_radP_eq : ∀ xP : FlagP,
    Module.finrank R (radPAt xP) = Module.finrank R P.solvableRadical
  /-- Constant parabolic nilradical rank
  $\mathrm{rk}_R \mathfrak{n}_P(x_P) = \mathrm{rk}_R \mathfrak{n}_P$. -/
  finrank_nilP_eq : ∀ xP : FlagP,
    Module.finrank R (nilPAt xP) = Module.finrank R P.parabolicNilradical

/-- Characterization of `PaperLib.LieAlgebra.ParabolicDecomposition.IsEquidimFlagBundle`. -/
@[grind =]
lemma isEquidimFlagBundle_iff {FlagB FlagP : Type*} (P : ParabolicDecomposition R L)
    (borelAt nilBAt : FlagB → LieSubalgebra R L) (radPAt nilPAt : FlagP → LieSubalgebra R L) :
    P.IsEquidimFlagBundle borelAt nilBAt radPAt nilPAt ↔
      (∀ xB, nilBAt xB ≤ borelAt xB) ∧
      (∀ xB, Module.finrank R (borelAt xB) = Module.finrank R P.borel) ∧
      (∀ xB, Module.finrank R (nilBAt xB) = Module.finrank R P.nilradical) ∧
      (∀ xP, nilPAt xP ≤ radPAt xP) ∧
      (∀ xP, Module.finrank R (radPAt xP) = Module.finrank R P.solvableRadical) ∧
      (∀ xP, Module.finrank R (nilPAt xP) = Module.finrank R P.parabolicNilradical) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Every equidimensional parabolic flag bundle satisfies
$Z_P(\mathfrak{n}, \mathfrak{n}_P) \subseteq X_{P,B}(\mathfrak{b}, \mathfrak{r}_P)$. -/
theorem IsEquidimFlagBundle.steinberg_subset {FlagB FlagP : Type*}
    {P : ParabolicDecomposition R L} {borelAt nilBAt : FlagB → LieSubalgebra R L}
    {radPAt nilPAt : FlagP → LieSubalgebra R L}
    [hBdl : P.IsEquidimFlagBundle borelAt nilBAt radPAt nilPAt] :
    parabolicSteinbergLocus nilBAt nilPAt ⊆ parabolicFiberProduct borelAt radPAt :=
  parabolicSteinbergLocus_subset_parabolicFiberProduct hBdl.nilB_le_borel hBdl.nilP_le_radP

/-- In an equidimensional parabolic flag bundle modeled on $P$, every solvable radical fiber
$\mathfrak{r}_P(x_P)$ satisfies $\mathrm{rk}_R \mathfrak{r}_P(x_P) =
\mathrm{rk}_R \mathfrak{r}_P$. -/
theorem IsEquidimFlagBundle.finrank_solvableRadical_eq {FlagB FlagP : Type*}
    (P : ParabolicDecomposition R L) (borelAt nilBAt : FlagB → LieSubalgebra R L)
    (radPAt nilPAt : FlagP → LieSubalgebra R L)
    [hBdl : P.IsEquidimFlagBundle borelAt nilBAt radPAt nilPAt] (xP : FlagP) :
    Module.finrank R (radPAt xP) = Module.finrank R P.solvableRadical :=
  hBdl.finrank_radP_eq xP

/-- Conjugating $(\mathfrak{b}, \mathfrak{n})$ and $(\mathfrak{r}_P, \mathfrak{n}_P)$ by families
of Lie algebra automorphisms $\varphi_B : \mathcal{F}_B \to (L \simeq_{\mathrm{Lie}} L)$ and
$\varphi_P : \mathcal{F}_P \to (L \simeq_{\mathrm{Lie}} L)$ yields an equidimensional parabolic
flag bundle for $P$ over any commutative ring $R$. -/
theorem isEquidimFlagBundle_of_lieEquiv {FlagB FlagP : Type*}
    (P : ParabolicDecomposition R L) (conjB : FlagB → (L ≃ₗ⁅R⁆ L)) (conjP : FlagP → (L ≃ₗ⁅R⁆ L)) :
    P.IsEquidimFlagBundle
      (fun xB ↦ P.borel.map (conjB xB : L →ₗ⁅R⁆ L))
      (fun xB ↦ P.nilradical.map (conjB xB : L →ₗ⁅R⁆ L))
      (fun xP ↦ P.solvableRadical.map (conjP xP : L →ₗ⁅R⁆ L))
      (fun xP ↦ P.parabolicNilradical.map (conjP xP : L →ₗ⁅R⁆ L)) where
  nilB_le_borel xB := by
    rw [LieSubalgebra.map_le_iff_le_comap]
    exact fun z hz ↦ (LieSubalgebra.mem_map _ _ _).mpr ⟨z, P.nilradical_le_borel hz, rfl⟩
  finrank_borel_eq xB := (PaperLib.LieSubalgebra.mapLinearEquiv (conjB xB) P.borel).symm.finrank_eq
  finrank_nilB_eq xB :=
    (PaperLib.LieSubalgebra.mapLinearEquiv (conjB xB) P.nilradical).symm.finrank_eq
  nilP_le_radP xP := by
    rw [LieSubalgebra.map_le_iff_le_comap]
    exact fun z hz ↦
      (LieSubalgebra.mem_map _ _ _).mpr ⟨z, P.parabolicNilradical_le_solvableRadical hz, rfl⟩
  finrank_radP_eq xP :=
    (PaperLib.LieSubalgebra.mapLinearEquiv (conjP xP) P.solvableRadical).symm.finrank_eq
  finrank_nilP_eq xP :=
    (PaperLib.LieSubalgebra.mapLinearEquiv (conjP xP) P.parabolicNilradical).symm.finrank_eq
end CommRing
section Field
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Over a field $K$ with $\dim_K L < \infty$, any $K$-subspace
$\mathfrak{n}_P^w \le \mathfrak{n}_P$ satisfies
$\mathrm{rel\,dim}(V_w / U_w; \mathfrak{n}_P^w) = \dim_K \mathfrak{z}_{L_P} +
(\dim_K \mathfrak{n}_P - \dim_K \mathfrak{n}_P^w)$. -/
theorem vectorBundleFiberDim_eq (P : ParabolicDecomposition K L)
    {wOppNilPSub : Submodule K L} (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule) :
    P.vectorBundleFiberDim wOppNilPSub =
      Module.finrank K P.leviCenter +
        (Module.finrank K P.parabolicNilradical - Module.finrank K wOppNilPSub) := by
  have hle : Module.finrank K wOppNilPSub ≤ Module.finrank K P.parabolicNilradical :=
    Submodule.finrank_mono hw
  have hrad := P.finrank_solvableRadical_eq_add
  rw [vectorBundleFiberDim_apply]
  omega

/-- Over a field $K$ with $\dim_K L < \infty$, whenever
$\mathfrak{n}_P = \mathfrak{n}_{P,w}^+ \oplus \mathfrak{n}_P^w$, one has
$\dim_K(\mathfrak{z}_{L_P} + \mathfrak{n}_{P,w}^+) =
\mathrm{rel\,dim}(V_w / U_w; \mathfrak{n}_P^w)$. -/
theorem finrank_bruhatFiberSubmodule_eq (P : ParabolicDecomposition K L)
    {wBorelNilPSub wOppNilPSub : Submodule K L}
    (hwNilP : P.parabolicNilradical.toSubmodule = wBorelNilPSub ⊔ wOppNilPSub)
    (hwDisj : Disjoint wBorelNilPSub wOppNilPSub) :
    Module.finrank K (P.bruhatFiberSubmodule wBorelNilPSub) =
      P.vectorBundleFiberDim wOppNilPSub := by
  have hwB_le : wBorelNilPSub ≤ P.parabolicNilradical.toSubmodule := hwNilP ▸ le_sup_left
  have hdisj_center : Disjoint P.leviCenter.toSubmodule wBorelNilPSub :=
    P.disjoint_parabolicNilradical_leviCenter.symm.mono_right hwB_le
  have hfib : Module.finrank K (P.bruhatFiberSubmodule wBorelNilPSub) =
      Module.finrank K P.leviCenter + Module.finrank K wBorelNilPSub :=
    finrank_sup_of_disjoint hdisj_center
  have hnilP : Module.finrank K P.parabolicNilradical =
      Module.finrank K wBorelNilPSub + Module.finrank K wOppNilPSub := by
    change Module.finrank K P.parabolicNilradical.toSubmodule = _
    rw [hwNilP]; exact finrank_sup_of_disjoint hwDisj
  have hrad := P.finrank_solvableRadical_eq_add
  rw [vectorBundleFiberDim_apply]
  omega

/-- Over a field $K$ with $\dim_K L < \infty$, for any $\mathfrak{n}_P^w \le \mathfrak{n}_P$,
the component dimension $\dim X_w(\mathfrak{n}_P^w) =
\dim_K L - \dim_K \mathfrak{b} + \dim_K \mathfrak{r}_P$ is independent of
$\mathfrak{n}_P^w$. -/
theorem fiberProductComponentDim_eq (P : ParabolicDecomposition K L)
    {wOppNilPSub : Submodule K L} (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule) :
    P.fiberProductComponentDim wOppNilPSub =
      Module.finrank K L - Module.finrank K P.borel + Module.finrank K P.solvableRadical := by
  have hle : Module.finrank K wOppNilPSub ≤ Module.finrank K P.parabolicNilradical :=
    Submodule.finrank_mono hw
  have hrad := P.finrank_solvableRadical_eq_add
  rw [fiberProductComponentDim_apply, bruhatOrbitDim_apply, vectorBundleFiberDim_apply]
  omega

/-- Under root symmetry over a field $K$ with $\dim_K L < \infty$, for any
$\mathfrak{n}_P^w \le \mathfrak{n}_P$,
$\dim U_w(\mathfrak{n}_P^w) = \dim_K L - \dim_K \mathfrak{p} +
\dim_K(\mathfrak{n}_P^w \oplus \mathfrak{n}_{L_P})$. -/
theorem bruhatOrbitDim_eq_of_maxCosetRep (P : ParabolicDecomposition K L) [P.IsRootSymmetric]
    {wOppNilPSub : Submodule K L} (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule) :
    P.bruhatOrbitDim wOppNilPSub =
      Module.finrank K L - Module.finrank K P.parabolic +
        Module.finrank K ↥(wOppNilPSub ⊔ P.leviNilradical.toSubmodule) := by
  have hmax : Module.finrank K ↥(wOppNilPSub ⊔ P.leviNilradical.toSubmodule) =
      Module.finrank K wOppNilPSub + Module.finrank K P.leviNilradical :=
    finrank_sup_of_disjoint (P.disjoint_leviNilradical_of_le hw)
  have hBP := P.finrank_borel_le_parabolic
  have hPG : Module.finrank K P.parabolic ≤ Module.finrank K L :=
    Submodule.finrank_le P.parabolic.toSubmodule
  have hPB := P.finrank_parabolic_sub_borel
  rw [bruhatOrbitDim_apply]
  omega

/-- Under root symmetry over a field $K$ with $\dim_K L < \infty$, for any
$\mathfrak{n}_P^w \le \mathfrak{n}_P$,
$\dim X_w(\mathfrak{n}_P^w) = \dim_K \mathfrak{n} + \dim_K \mathfrak{n}_P +
\dim_K \mathfrak{z}_{L_P}$. -/
theorem fiberProductComponentDim_eq_sum (P : ParabolicDecomposition K L) [P.IsRootSymmetric]
    {wOppNilPSub : Submodule K L} (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule) :
    P.fiberProductComponentDim wOppNilPSub =
      Module.finrank K P.nilradical + Module.finrank K P.parabolicNilradical +
        Module.finrank K P.leviCenter := by
  rw [P.fiberProductComponentDim_eq hw, P.finrank_sub_borel, P.finrank_solvableRadical_eq_add,
    add_assoc]

/-- Under root symmetry over a field $K$ with $\dim_K L < \infty$, for any
$\mathfrak{n}_P^w \le \mathfrak{n}_P$,
$\dim Z_w = \dim X_w(\mathfrak{n}_P^w) - \dim_K \mathfrak{z}_{L_P}$. -/
theorem steinbergComponentDim_eq (P : ParabolicDecomposition K L) [P.IsRootSymmetric]
    {wOppNilPSub : Submodule K L} (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule) :
    P.steinbergComponentDim =
      P.fiberProductComponentDim wOppNilPSub - Module.finrank K P.leviCenter := by
  have hcomp := P.fiberProductComponentDim_eq_sum hw
  rw [steinbergComponentDim_def]
  omega

/-- Rank-nullity tangent-space smoothness criterion for a root-symmetric parabolic decomposition
over a field $K$ with $\dim_K L < \infty$: given a $K$-linear differential
$\mathrm{d}\pi_x : T_x X_w \to T_{\pi(x)} \overline{U_w}$ between finite-dimensional $K$-vector
spaces, subspaces $\mathfrak{n}_P^w \le \mathfrak{n}_P$ and
$W'_{w'} \le \mathfrak{n}_P^w + \mathfrak{n}_{L_P}$, and an internal direct sum
$\mathfrak{z}_{L_P} = \mathfrak{z}_{\mathrm{fix}} \oplus \mathfrak{z}_{\mathrm{mov}}$, the stated
dimension bounds force $\dim_K T_x X_w = \dim X_w(\mathfrak{n}_P^w)$. -/
theorem tangentDim_eq_componentDim_of_smooth_orbit (P : ParabolicDecomposition K L)
    [P.IsRootSymmetric]
    {TxXw TpiUw : Type*} [AddCommGroup TxXw] [Module K TxXw] [FiniteDimensional K TxXw]
    [AddCommGroup TpiUw] [Module K TpiUw] [FiniteDimensional K TpiUw]
    (dPi : TxXw →ₗ[K] TpiUw)
    {wOppNilPSub w'MaxSub fixedCenter movedCenter : Submodule K L}
    (hw : wOppNilPSub ≤ P.parabolicNilradical.toSubmodule)
    (hw' : w'MaxSub ≤ wOppNilPSub ⊔ P.leviNilradical.toSubmodule)
    (hCenter : P.leviCenter.toSubmodule = fixedCenter ⊔ movedCenter)
    (hCenterDisj : Disjoint fixedCenter movedCenter)
    (hlower : P.fiberProductComponentDim wOppNilPSub ≤ Module.finrank K TxXw)
    (hker : Module.finrank K (LinearMap.ker dPi) ≤
      Module.finrank K fixedCenter +
        (Module.finrank K P.nilradical - Module.finrank K w'MaxSub))
    (hsmoothUw : Module.finrank K TpiUw = P.bruhatOrbitDim wOppNilPSub)
    (hmoved : Module.finrank K movedCenter =
      Module.finrank K ↥(wOppNilPSub ⊔ P.leviNilradical.toSubmodule) -
        Module.finrank K w'MaxSub) :
    Module.finrank K TxXw = P.fiberProductComponentDim wOppNilPSub := by
  have hrn : Module.finrank K TxXw ≤
      Module.finrank K TpiUw + Module.finrank K (LinearMap.ker dPi) := by
    rw [← LinearMap.finrank_range_add_finrank_ker dPi]
    exact Nat.add_le_add_right (Submodule.finrank_le (LinearMap.range dPi)) _
  have hcenter_sum : Module.finrank K P.leviCenter =
      Module.finrank K fixedCenter + Module.finrank K movedCenter := by
    change Module.finrank K P.leviCenter.toSubmodule = _
    rw [hCenter]; exact finrank_sup_of_disjoint hCenterDisj
  have hmov_add : Module.finrank K movedCenter + Module.finrank K w'MaxSub =
      Module.finrank K wOppNilPSub + Module.finrank K P.leviNilradical := by
    rw [hmoved, Nat.sub_add_cancel (Submodule.finrank_mono hw')]
    exact finrank_sup_of_disjoint (P.disjoint_leviNilradical_of_le hw)
  have hw_le : Module.finrank K wOppNilPSub ≤ Module.finrank K P.parabolicNilradical :=
    Submodule.finrank_mono hw
  have hcomp := P.fiberProductComponentDim_eq_sum hw
  have hsmooth : Module.finrank K TpiUw =
      Module.finrank K P.nilradical + Module.finrank K wOppNilPSub := by
    rw [hsmoothUw, bruhatOrbitDim_apply, P.finrank_sub_borel]
  have hnil := P.finrank_nilradical_eq_add
  exact le_antisymm (by
    calc Module.finrank K TxXw
      _ ≤ Module.finrank K TpiUw + Module.finrank K (LinearMap.ker dPi) := hrn
      _ ≤ (Module.finrank K P.nilradical + Module.finrank K wOppNilPSub) +
            (Module.finrank K fixedCenter +
              (Module.finrank K P.nilradical - Module.finrank K w'MaxSub)) := by
          rw [hsmooth]; exact Nat.add_le_add_left hker _
      _ = P.fiberProductComponentDim wOppNilPSub := by
          clear hmoved hker hrn hsmoothUw hsmooth hlower; omega) hlower
end Field
end ParabolicDecomposition
end PaperLib.LieAlgebra

namespace PaperLib.LieAlgebra.SpecialLinear
open _root_.LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Weyl conjugation by `Equiv.Perm (Fin 3)` equips `sl3MaximalParabolicDecomposition R` with an
equidimensional parabolic flag bundle over any commutative ring $R$. -/
theorem isEquidimFlagBundle_sl3Weyl (R : Type*) [CommRing R] :
    (sl3MaximalParabolicDecomposition R).IsEquidimFlagBundle
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3Borel R).map (permConjLieEquiv R w : sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R))
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3Nilradical R).map (permConjLieEquiv R w : sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R))
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3SolvableRadical R).map (permConjLieEquiv R w : sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R))
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3ParabolicNilradical R).map (permConjLieEquiv R w : sl (Fin 3) R →ₗ⁅R⁆ sl (Fin 3) R)) :=
  PaperLib.LieAlgebra.ParabolicDecomposition.isEquidimFlagBundle_of_lieEquiv
    (sl3MaximalParabolicDecomposition R) (permConjLieEquiv R) (permConjLieEquiv R)

/-- Over any field $K$ and any $K$-subspace $\mathfrak{n}_P^w \le \mathfrak{n}_P$, the component
dimension $\dim X_w(\mathfrak{n}_P^w)$ for `sl3MaximalParabolicDecomposition K` equals $6$. -/
theorem fiberProductComponentDim_sl3 (K : Type*) [Field K]
    {wOppNilPSub : Submodule K (sl (Fin 3) K)}
    (hw : wOppNilPSub ≤ (sl3ParabolicNilradical K).toSubmodule) :
    (sl3MaximalParabolicDecomposition K).fiberProductComponentDim wOppNilPSub = 6 := by
  rw [(sl3MaximalParabolicDecomposition K).fiberProductComponentDim_eq_sum hw,
    sl3MaximalParabolicDecomposition_nilradical,
    sl3MaximalParabolicDecomposition_parabolicNilradical,
    sl3MaximalParabolicDecomposition_leviCenter,
    finrank_sl3Nilradical, finrank_sl3ParabolicNilradical, finrank_sl3LeviCenter]

/-- Over any field $K$, the Steinberg component dimension $\dim Z_w$ for
`sl3MaximalParabolicDecomposition K` equals $5$. -/
theorem steinbergComponentDim_sl3 (K : Type*) [Field K] :
    (sl3MaximalParabolicDecomposition K).steinbergComponentDim = 5 := by
  rw [PaperLib.LieAlgebra.ParabolicDecomposition.steinbergComponentDim_def,
    sl3MaximalParabolicDecomposition_nilradical,
    sl3MaximalParabolicDecomposition_parabolicNilradical,
    finrank_sl3Nilradical, finrank_sl3ParabolicNilradical]

/-- Replacing $w \mapsto \mathrm{Ad}(w)(\mathfrak{n})$ by $w \mapsto 0$ on
`Equiv.Perm (Fin 3)` violates `IsEquidimFlagBundle` for `sl3MaximalParabolicDecomposition K` over
any field $K$. -/
theorem not_isEquidimFlagBundle_sl3BotNil (K : Type*) [Field K] :
    ¬ (sl3MaximalParabolicDecomposition K).IsEquidimFlagBundle
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3Borel K).map (permConjLieEquiv K w : sl (Fin 3) K →ₗ⁅K⁆ sl (Fin 3) K))
      (fun _ : Equiv.Perm (Fin 3) ↦ (⊥ : LieSubalgebra K (sl (Fin 3) K)))
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3SolvableRadical K).map (permConjLieEquiv K w : sl (Fin 3) K →ₗ⁅K⁆ sl (Fin 3) K))
      (fun w : Equiv.Perm (Fin 3) ↦
        (sl3ParabolicNilradical K).map
          (permConjLieEquiv K w : sl (Fin 3) K →ₗ⁅K⁆ sl (Fin 3) K)) := by
  intro hBdl
  have h := hBdl.finrank_nilB_eq 1
  rw [sl3MaximalParabolicDecomposition_nilradical, finrank_sl3Nilradical] at h
  have hbot : Module.finrank K (⊥ : LieSubalgebra K (sl (Fin 3) K)) = 0 :=
    finrank_bot K (sl (Fin 3) K)
  omega

/-- Non-vacuity witness for `PaperLib.LieAlgebra.ParabolicDecomposition.IsEquidimFlagBundle` over
any nontrivial commutative ring $R$: `sl3MaximalParabolicDecomposition R` admits an equidimensional
parabolic flag bundle on `Equiv.Perm (Fin 3)` with non-constant Borel fibers. -/
theorem exists_nontrivial_isEquidimFlagBundle_sl3 (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (borelAt nilBAt radPAt nilPAt : Equiv.Perm (Fin 3) → LieSubalgebra R (sl (Fin 3) R)),
      (sl3MaximalParabolicDecomposition R).IsEquidimFlagBundle borelAt nilBAt radPAt nilPAt ∧
        borelAt (Equiv.swap 0 1) ≠ borelAt 1 :=
  ⟨_, _, _, _, isEquidimFlagBundle_sl3Weyl R, map_sl3Borel_swap01_ne R⟩

/-- Non-tautology witness for `PaperLib.LieAlgebra.ParabolicDecomposition.IsEquidimFlagBundle` over
any field $K$: there exist Lie-subalgebra families on `Equiv.Perm (Fin 3)` failing
`IsEquidimFlagBundle` for `sl3MaximalParabolicDecomposition K`. -/
theorem exists_not_isEquidimFlagBundle_sl3 (K : Type*) [Field K] :
    ∃ (borelAt nilBAt radPAt nilPAt : Equiv.Perm (Fin 3) → LieSubalgebra K (sl (Fin 3) K)),
      ¬ (sl3MaximalParabolicDecomposition K).IsEquidimFlagBundle borelAt nilBAt radPAt nilPAt :=
  ⟨_, _, _, _, not_isEquidimFlagBundle_sl3BotNil K⟩
end PaperLib.LieAlgebra.SpecialLinear
