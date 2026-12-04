/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import TauCeti.AlgebraicTopology.Cohomology.Slant
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass

/-!
# Künneth Slant Pairings, Chern Slant Products, and Singular Euler Slants

This module develops bilinear Künneth slant pairings on tensor products of modules, Chern and first
Chern slant products of formal root families over tensor-product algebras, homology-isomorphism
slant descent on chain complexes, and singular Euler class slant naturality over product spaces.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicTopology.CharacteristicClass.tensorSlant`: Künneth slant pairing
  $(M \otimes_R N) \to_R P \to_R M$ induced by an $R$-bilinear pairing $N \to_R P \to_R R$.
* `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.firstChernSlant`: $k$-th and first Chern slant
  products of formal splitting roots $x : \iota \to A \otimes_R B$.
* `PaperLib.AlgebraicTopology.CharacteristicClass.homologyLinearEquivOfQuasiIsoAt`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.homologyLinearEquivOfBijective`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.slantDescent`: canonical $R_0$-linear homology
  equivalences and descended slant maps along degreewise quasi-isomorphisms.
* `PaperLib.AlgebraicTopology.CharacteristicClass.twoTorusZeroDiffComplex`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.twoTorusSwapChainMap`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.twoTorusFstProjChainMap`: zero-differential
  two-torus chain complex over $\mathbb{Z}$ together with its coordinate-swap automorphism and
  first-coordinate projection.
* `PaperLib.AlgebraicTopology.CharacteristicClass.uliftIntMod`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.uliftIntMulHom`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.toModuleCatIntCohomology`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.ofModuleCatIntCohomology`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.singularEulerSlant`: small integral coefficient
  object $\mathrm{ULift}\,\mathbb{Z}$, integer multiplication pairing, linear-enrichment transports,
  and singular Euler slant product $z \mapsto e(E, o) / z$.

## Main results

* `PaperLib.AlgebraicTopology.CharacteristicClass.tensorSlant_tmul`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.tensorSlant_map_left`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.tensorSlant_map_right`: pure-tensor evaluation,
  left covariance, and right adjoint naturality of the Künneth slant pairing.
* `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant_zero`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant_one`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.firstChernSlant_sumElim`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.firstChernSlant_pullback`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant_comp_equiv`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant_pullback`: normalization, Whitney
  additivity, reindexing invariance, and pullback naturality of Chern slant products.
* `PaperLib.AlgebraicTopology.CharacteristicClass.quasiIsoAt_moduleCat_iff_bijective`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.slantDescent_comp_homologyMap`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.comp_homologyMap_eq_iff_eq_slantDescent`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.exists_quasiIsoAt_twoTorus`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.not_quasiIsoAt_twoTorusFstProj`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.exists_not_quasiIsoAt_twoTorus`: homology-map
  bijectivity equivalence, uniqueness of descended slant maps, and positive and negative two-torus
  quasi-isomorphism witnesses.
* `PaperLib.AlgebraicTopology.CharacteristicClass.singularSlant_eulerClass_pullback`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.singularEulerSlant_neg`,
  `PaperLib.AlgebraicTopology.CharacteristicClass.singularEulerSlant_pullback`: orientation
  reversal and pullback naturality of the singular Euler slant product.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Chapter 2 and Section 3.B (Theorem 3.15), ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, 3rd ed., Ch. XVI,
  Sections 1–2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, New York, 1966, Chapter 5 and Chapter 6.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §§9, 14.

## Tags

slant product, Künneth pairing, Chern class, Euler class, quasi-isomorphism, singular cohomology
-/

public section

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct
open _root_.AlgebraicTopology (chernClass firstChernClass chernClass_zero chernClass_one
  chernClass_comp_equiv firstChernClass_sumElim firstChernClass_comp_equiv map_chernClass
  singularHomologyFunctor)

namespace PaperLib.AlgebraicTopology.CharacteristicClass

/-! ### 1. Künneth Slant Pairings on Tensor Products of Modules -/

section TensorSlant

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Künneth slant pairing $(M \otimes_R N) \to_R P \to_R M$ sending $m \otimes_R n$ and $p \in P$
to $\mathrm{pair}(n, p) \cdot m$. -/
def tensorSlant (pair : N →ₗ[R] P →ₗ[R] R) : (M ⊗[R] N) →ₗ[R] P →ₗ[R] M :=
  TensorProduct.lift
    { toFun := fun m ↦
        { toFun := fun n ↦ (LinearMap.lsmul R M).flip m ∘ₗ pair n
          map_add' := fun _ _ ↦ by ext; simp [add_smul]
          map_smul' := fun _ _ ↦ by ext; simp [mul_smul] }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun r m ↦ by ext n p; simp [smul_comm r (pair n p) m] }

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CharacteristicClass.tensorSlant`. -/
lemma tensorSlant_def (pair : N →ₗ[R] P →ₗ[R] R) :
    tensorSlant (M := M) pair =
      TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun n ↦ (LinearMap.lsmul R M).flip m ∘ₗ pair n
              map_add' := fun _ _ ↦ by ext; simp [add_smul]
              map_smul' := fun _ _ ↦ by ext; simp [mul_smul] }
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun r m ↦ by ext n p; simp [smul_comm r (pair n p) m] } := by
  rfl

/-- Action of `PaperLib.AlgebraicTopology.CharacteristicClass.tensorSlant` on a pure tensor:
$(m \otimes_R n) / p = \mathrm{pair}(n, p) \cdot m$. -/
@[simp, grind =] lemma tensorSlant_tmul (pair : N →ₗ[R] P →ₗ[R] R) (m : M) (n : N) (p : P) :
    tensorSlant pair (m ⊗ₜ[R] n) p = pair n p • m := by
  rfl

/-- The zero pairing induces the zero Künneth slant map. -/
@[simp] theorem tensorSlant_zero :
    tensorSlant (M := M) (0 : N →ₗ[R] P →ₗ[R] R) = 0 :=
  TensorProduct.ext' fun _ _ ↦ by ext; simp

/-- Left covariance $((g \otimes_R \mathrm{id}_N)w)/(-) = g \circ (w/(-))$. -/
theorem tensorSlant_map_left {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂]
    (pair : N →ₗ[R] P →ₗ[R] R) (g : M →ₗ[R] M₂) (w : M ⊗[R] N) :
    tensorSlant pair (TensorProduct.map g (LinearMap.id : N →ₗ[R] N) w) =
      g.comp (tensorSlant pair w) := by
  have h : (tensorSlant (M := M₂) pair).comp
        (TensorProduct.map g (LinearMap.id : N →ₗ[R] N)) =
      (LinearMap.llcomp R P M M₂ g).comp (tensorSlant pair) :=
    TensorProduct.ext' fun _ _ ↦ by ext; simp
  exact DFunLike.congr_fun h w

/-- Right adjoint naturality: if $\mathrm{pair}'(\pi^*(n), p') = \mathrm{pair}(n, \pi_*(p'))$, then
$((\mathrm{id}_M \otimes_R \pi^*)w)/'(-) = (w/(-)) \circ \pi_*$. -/
theorem tensorSlant_map_right {N' P' : Type*} [AddCommMonoid N'] [Module R N']
    [AddCommMonoid P'] [Module R P'] (pair' : N' →ₗ[R] P' →ₗ[R] R) (pair : N →ₗ[R] P →ₗ[R] R)
    (πStar : N →ₗ[R] N') (πPush : P' →ₗ[R] P)
    (hadj : ∀ (n : N) (p' : P'), pair' (πStar n) p' = pair n (πPush p')) (w : M ⊗[R] N) :
    tensorSlant pair' (TensorProduct.map (LinearMap.id : M →ₗ[R] M) πStar w) =
      (tensorSlant pair w).comp πPush := by
  have h : (tensorSlant (M := M) pair').comp
        (TensorProduct.map (LinearMap.id : M →ₗ[R] M) πStar) =
      (LinearMap.llcomp R P' P M).flip πPush ∘ₗ tensorSlant pair :=
    TensorProduct.ext' fun _ _ ↦ by ext; simp [hadj]
  exact DFunLike.congr_fun h w

end TensorSlant

/-! ### 2. Chern Slant Products and Naturality -/

section ChernSlant

variable {R A B P ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] [AddCommMonoid P] [Module R P] [Fintype ι]

/-- The $k$-th Chern slant product $c_k(x)/ : P \to_R A$ of formal roots
$x : \iota \to A \otimes_R B$. -/
noncomputable def chernSlant (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) (k : ℕ) : P →ₗ[R] A :=
  tensorSlant pair (chernClass x k)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant`. -/
lemma chernSlant_def (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) (k : ℕ) :
    chernSlant pair x k = tensorSlant pair (chernClass x k) := by
  rfl

/-- The first Chern slant product $c_1(x)/ : P \to_R A$ on $x : \iota \to A \otimes_R B$. -/
def firstChernSlant (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) : P →ₗ[R] A :=
  tensorSlant pair (firstChernClass x)

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CharacteristicClass.firstChernSlant`. -/
lemma firstChernSlant_def (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) :
    firstChernSlant pair x = tensorSlant pair (firstChernClass x) := by
  rfl

/-- Degree-$0$ evaluation $c_0(x)/p = \langle 1_B, p \rangle \cdot 1_A$. -/
@[simp, grind =] theorem chernSlant_zero (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) (p : P) :
    chernSlant pair x 0 p = pair 1 p • (1 : A) := by
  rw [chernSlant_def, chernClass_zero, Algebra.TensorProduct.one_def, tensorSlant_tmul]

/-- Degree-$1$ identification $c_1(x)/ = \mathrm{firstChernSlant}(x)$. -/
@[simp, grind =] theorem chernSlant_one (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) :
    chernSlant pair x 1 = firstChernSlant pair x := by
  rw [chernSlant_def, chernClass_one, firstChernSlant_def]

/-- Bijection invariance of `PaperLib.AlgebraicTopology.CharacteristicClass.chernSlant`. -/
@[simp, grind =] theorem chernSlant_comp_equiv {κ : Type*} [Fintype κ]
    (pair : B →ₗ[R] P →ₗ[R] R) (e : κ ≃ ι) (x : ι → A ⊗[R] B) (k : ℕ) :
    chernSlant pair (x ∘ e) k = chernSlant pair x k := by
  rw [chernSlant_def, chernClass_comp_equiv, ← chernSlant_def]

/-- Bijection invariance of `PaperLib.AlgebraicTopology.CharacteristicClass.firstChernSlant`. -/
@[simp, grind =] theorem firstChernSlant_comp_equiv {κ : Type*} [Fintype κ]
    (pair : B →ₗ[R] P →ₗ[R] R) (e : κ ≃ ι) (x : ι → A ⊗[R] B) :
    firstChernSlant pair (x ∘ e) = firstChernSlant pair x := by
  rw [firstChernSlant_def, firstChernClass_comp_equiv, ← firstChernSlant_def]

/-- Whitney sum additivity $c_1(x \oplus y)/ = c_1(x)/ + c_1(y)/$. -/
@[simp, grind =] theorem firstChernSlant_sumElim {κ : Type*} [Fintype κ]
    (pair : B →ₗ[R] P →ₗ[R] R) (x : ι → A ⊗[R] B) (y : κ → A ⊗[R] B) :
    firstChernSlant pair (Sum.elim x y) = firstChernSlant pair x + firstChernSlant pair y := by
  rw [firstChernSlant_def, firstChernClass_sumElim, map_add, ← firstChernSlant_def,
    ← firstChernSlant_def]

/-- Pullback naturality $c_k((\mathrm{id}_A \otimes_R \pi^*) \circ x)/ = (c_k(x)/) \circ \pi_*$. -/
theorem chernSlant_pullback {B' P' : Type*} [CommSemiring B'] [Algebra R B']
    [AddCommMonoid P'] [Module R P'] (pair' : B' →ₗ[R] P' →ₗ[R] R) (pair : B →ₗ[R] P →ₗ[R] R)
    (πStar : B →ₐ[R] B') (πPush : P' →ₗ[R] P)
    (hadj : ∀ (b : B) (p' : P'), pair' (πStar b) p' = pair b (πPush p'))
    (x : ι → A ⊗[R] B) (k : ℕ) :
    chernSlant pair' (fun i ↦ Algebra.TensorProduct.map (AlgHom.id R A) πStar (x i)) k =
      (chernSlant pair x k).comp πPush := by
  have halg : ∀ w : A ⊗[R] B, Algebra.TensorProduct.map (AlgHom.id R A) πStar w =
      TensorProduct.map (LinearMap.id : A →ₗ[R] A) πStar.toLinearMap w := fun w ↦ by
    have h : (Algebra.TensorProduct.map (AlgHom.id R A) πStar).toLinearMap.restrictScalars R =
        TensorProduct.map (LinearMap.id : A →ₗ[R] A) πStar.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    exact DFunLike.congr_fun h w
  have hmap : chernClass (fun i ↦ Algebra.TensorProduct.map (AlgHom.id R A) πStar (x i)) k =
      TensorProduct.map (LinearMap.id : A →ₗ[R] A) πStar.toLinearMap (chernClass x k) :=
    (map_chernClass (Algebra.TensorProduct.map (AlgHom.id R A) πStar).toRingHom x k).symm.trans
      (halg (chernClass x k))
  rw [chernSlant_def, hmap, tensorSlant_map_right pair' pair πStar.toLinearMap πPush hadj,
    ← chernSlant_def]

/-- Pullback naturality of the first Chern slant product. -/
theorem firstChernSlant_pullback {B' P' : Type*} [CommSemiring B'] [Algebra R B']
    [AddCommMonoid P'] [Module R P'] (pair' : B' →ₗ[R] P' →ₗ[R] R) (pair : B →ₗ[R] P →ₗ[R] R)
    (πStar : B →ₐ[R] B') (πPush : P' →ₗ[R] P)
    (hadj : ∀ (b : B) (p' : P'), pair' (πStar b) p' = pair b (πPush p'))
    (x : ι → A ⊗[R] B) :
    firstChernSlant pair' (fun i ↦ Algebra.TensorProduct.map (AlgHom.id R A) πStar (x i)) =
      (firstChernSlant pair x).comp πPush := by
  rw [← chernSlant_one, ← chernSlant_one]
  exact chernSlant_pullback pair' pair πStar πPush hadj x 1

end ChernSlant

/-! ### 3. Homology-Isomorphism Slant Descent and Two-Torus Witnesses -/

section HomologyDescent

/-- In `ModuleCat R₀`, `QuasiIsoAt f q` is equivalent to bijectivity of `homologyMap f q`. -/
theorem quasiIsoAt_moduleCat_iff_bijective {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) :
    QuasiIsoAt f q ↔ Function.Bijective (homologyMap f q) := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]

/-- Canonical $R_0$-linear equivalence $H_q(C) \simeq_{R_0} H_q(D)$ from `[QuasiIsoAt f q]`. -/
noncomputable def homologyLinearEquivOfQuasiIsoAt {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q] :
    C.homology q ≃ₗ[R₀] D.homology q :=
  (isoOfQuasiIsoAt f q).toLinearEquiv

/-- Evaluating `homologyLinearEquivOfQuasiIsoAt f q` on $z \in H_q(C)$ returns
`homologyMap f q z`. -/
@[simp, grind =] theorem homologyLinearEquivOfQuasiIsoAt_apply {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (z : C.homology q) :
    homologyLinearEquivOfQuasiIsoAt f q z = homologyMap f q z := by
  rfl

/-- Applying `homologyMap f q` to `(homologyLinearEquivOfQuasiIsoAt f q).symm w` recovers `w`. -/
@[simp] theorem homologyMap_homologyLinearEquivOfQuasiIsoAt_symm {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (w : D.homology q) :
    homologyMap f q ((homologyLinearEquivOfQuasiIsoAt f q).symm w) = w :=
  (homologyLinearEquivOfQuasiIsoAt f q).apply_symm_apply w

/-- Applying `(homologyLinearEquivOfQuasiIsoAt f q).symm` to `homologyMap f q z` recovers `z`. -/
@[simp] theorem homologyLinearEquivOfQuasiIsoAt_symm_homologyMap {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (z : C.homology q) :
    (homologyLinearEquivOfQuasiIsoAt f q).symm (homologyMap f q z) = z :=
  (homologyLinearEquivOfQuasiIsoAt f q).symm_apply_apply z

/-- Canonical $R_0$-linear equivalence $H_q(C) \simeq_{R_0} H_q(D)$ from bijectivity of $H_q(f)$. -/
noncomputable def homologyLinearEquivOfBijective {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ)
    (hf : Function.Bijective (homologyMap f q)) : C.homology q ≃ₗ[R₀] D.homology q :=
  LinearEquiv.ofBijective (homologyMap f q).hom hf

/-- Evaluating `homologyLinearEquivOfBijective f q hf` on $z \in H_q(C)$ returns
`homologyMap f q z`. -/
@[simp, grind =] theorem homologyLinearEquivOfBijective_apply {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ)
    (hf : Function.Bijective (homologyMap f q)) (z : C.homology q) :
    homologyLinearEquivOfBijective f q hf z = homologyMap f q z := by
  rfl

/-- Applying `homologyMap f q` to `(homologyLinearEquivOfBijective f q hf).symm w` recovers `w`. -/
@[simp] theorem homologyMap_homologyLinearEquivOfBijective_symm {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ)
    (hf : Function.Bijective (homologyMap f q)) (w : D.homology q) :
    homologyMap f q ((homologyLinearEquivOfBijective f q hf).symm w) = w :=
  (homologyLinearEquivOfBijective f q hf).apply_symm_apply w

/-- Applying `(homologyLinearEquivOfBijective f q hf).symm` to `homologyMap f q z` recovers `z`. -/
@[simp] theorem homologyLinearEquivOfBijective_symm_homologyMap {R₀ : Type*} [Ring R₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ)
    (hf : Function.Bijective (homologyMap f q)) (z : C.homology q) :
    (homologyLinearEquivOfBijective f q hf).symm (homologyMap f q z) = z :=
  (homologyLinearEquivOfBijective f q hf).symm_apply_apply z

/-- Descended slant map $S \circ \Phi_{f,q}^{-1} : H_q(D) \to_{R_0} M_0$ along
`[QuasiIsoAt f q]`. -/
noncomputable def slantDescent {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀] [Module R₀ M₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (S : C.homology q →ₗ[R₀] M₀) : D.homology q →ₗ[R₀] M₀ :=
  S.comp (homologyLinearEquivOfQuasiIsoAt f q).symm.toLinearMap

/-- Definitional expansion of `PaperLib.AlgebraicTopology.CharacteristicClass.slantDescent`. -/
lemma slantDescent_def {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀] [Module R₀ M₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (S : C.homology q →ₗ[R₀] M₀) :
    slantDescent f q S = S.comp (homologyLinearEquivOfQuasiIsoAt f q).symm.toLinearMap := by
  rfl

/-- Pointwise evaluation of `PaperLib.AlgebraicTopology.CharacteristicClass.slantDescent`. -/
theorem slantDescent_apply {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀] [Module R₀ M₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (S : C.homology q →ₗ[R₀] M₀) (w : D.homology q) :
    slantDescent f q S w = S ((homologyLinearEquivOfQuasiIsoAt f q).symm w) := by
  rfl

/-- `slantDescent f q` sends the zero map to zero. -/
@[simp] theorem slantDescent_zero {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀] [Module R₀ M₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q] :
    slantDescent f q (0 : C.homology q →ₗ[R₀] M₀) = 0 := by
  ext w
  simp [slantDescent_apply]

/-- `slantDescent f q` preserves addition of linear maps. -/
@[simp] theorem slantDescent_add {R₀ M₀ : Type*} [Ring R₀] [AddCommGroup M₀] [Module R₀ M₀]
    {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ) [QuasiIsoAt f q]
    (S₁ S₂ : C.homology q →ₗ[R₀] M₀) :
    slantDescent f q (S₁ + S₂) = slantDescent f q S₁ + slantDescent f q S₂ := by
  ext w
  simp [slantDescent_apply]

/-- Precomposing `slantDescent f q S` with `homologyMap f q` recovers $S$. -/
@[simp] theorem slantDescent_comp_homologyMap {R₀ M₀ : Type*} [Ring R₀]
    [AddCommGroup M₀] [Module R₀ M₀] {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ)
    [QuasiIsoAt f q] (S : C.homology q →ₗ[R₀] M₀) :
    (slantDescent f q S).comp (homologyMap f q).hom = S := by
  ext z
  simp [slantDescent_apply]

/-- Uniqueness characterization: `slantDescent f q S` is the unique $R_0$-linear map whose
precomposition with `homologyMap f q` equals $S$. -/
theorem comp_homologyMap_eq_iff_eq_slantDescent {R₀ M₀ : Type*} [Ring R₀]
    [AddCommGroup M₀] [Module R₀ M₀] {C D : ChainComplex (ModuleCat R₀) ℕ} (f : C ⟶ D) (q : ℕ)
    [QuasiIsoAt f q] (S : C.homology q →ₗ[R₀] M₀) (T : D.homology q →ₗ[R₀] M₀) :
    T.comp (homologyMap f q).hom = S ↔ T = slantDescent f q S := by
  refine ⟨fun h ↦ LinearMap.ext fun w ↦ ?_, fun h ↦ h ▸ slantDescent_comp_homologyMap f q S⟩
  have hw : (homologyMap f q).hom ((homologyLinearEquivOfQuasiIsoAt f q).symm w) = w :=
    (homologyLinearEquivOfQuasiIsoAt f q).apply_symm_apply w
  calc T w
    _ = T ((homologyMap f q).hom ((homologyLinearEquivOfQuasiIsoAt f q).symm w)) := by rw [hw]
    _ = S ((homologyLinearEquivOfQuasiIsoAt f q).symm w) :=
        DFunLike.congr_fun h ((homologyLinearEquivOfQuasiIsoAt f q).symm w)

/-- Zero-differential two-torus chain complex over $\mathbb{Z}$ with terms $\mathbb{Z} \times
\mathbb{Z}$. -/
abbrev twoTorusZeroDiffComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  HomologicalComplex.graded (ComplexShape.down ℕ) (fun _ ↦ ModuleCat.of ℤ (ℤ × ℤ))

/-- Coordinate-swap chain automorphism $(a, b) \mapsto (b, a)$ on `twoTorusZeroDiffComplex`. -/
def twoTorusSwapChainMap : twoTorusZeroDiffComplex ⟶ twoTorusZeroDiffComplex where
  f _ := ModuleCat.ofHom (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap

/-- Pointwise evaluation of `twoTorusSwapChainMap` in degree $q$: $(a, b) \mapsto (b, a)$. -/
theorem twoTorusSwapChainMap_f_apply (q : ℕ) (x : ℤ × ℤ) :
    twoTorusSwapChainMap.f q x = (x.2, x.1) := by
  rfl

/-- `twoTorusSwapChainMap` is an isomorphism of chain complexes. -/
instance instIsIsoTwoTorusSwap : IsIso twoTorusSwapChainMap :=
  ⟨⟨{ f _ := ModuleCat.ofHom (LinearEquiv.prodComm ℤ ℤ ℤ).symm.toLinearMap },
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun ⟨_, _⟩ ↦ rfl),
    HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun ⟨_, _⟩ ↦ rfl)⟩⟩

/-- Positive witness: `twoTorusSwapChainMap` is a non-identity chain map inducing a bijection on
$H_q$ for every $q \in \mathbb{N}$. -/
theorem exists_quasiIsoAt_twoTorus (q : ℕ) :
    ∃ f : twoTorusZeroDiffComplex ⟶ twoTorusZeroDiffComplex,
      f ≠ 𝟙 _ ∧ QuasiIsoAt f q := by
  refine ⟨twoTorusSwapChainMap, fun h ↦ ?_, inferInstance⟩
  have heval : twoTorusSwapChainMap.f q ((1, 0) : ℤ × ℤ) = (1, 0) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h q) (1, 0)
  have h10 : ((0, 1) : ℤ × ℤ).1 = (1, 0).1 := congrArg Prod.fst heval
  omega

/-- First-coordinate projection chain map $(a, b) \mapsto (a, 0)$ on `twoTorusZeroDiffComplex`. -/
def twoTorusFstProjChainMap : twoTorusZeroDiffComplex ⟶ twoTorusZeroDiffComplex where
  f _ := ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))

/-- Pointwise evaluation of `twoTorusFstProjChainMap` in degree $q$: $(a, b) \mapsto (a, 0)$. -/
theorem twoTorusFstProjChainMap_f_apply (q : ℕ) (x : ℤ × ℤ) :
    twoTorusFstProjChainMap.f q x = (x.1, 0) := by
  rfl

/-- `twoTorusFstProjChainMap` fails `QuasiIsoAt` in every degree $q \in \mathbb{N}$. -/
theorem not_quasiIsoAt_twoTorusFstProj (q : ℕ) : ¬ QuasiIsoAt twoTorusFstProjChainMap q := by
  rw [quasiIsoAt_moduleCat_iff_bijective]
  intro hbij
  have hcyc : (twoTorusZeroDiffComplex.iCyclesIso q _ rfl rfl).inv ≫
      cyclesMap twoTorusFstProjChainMap q =
      twoTorusFstProjChainMap.f q ≫ (twoTorusZeroDiffComplex.iCyclesIso q _ rfl rfl).inv := by
    rw [← cancel_mono (twoTorusZeroDiffComplex.iCycles q), Category.assoc, Category.assoc,
      cyclesMap_i]
    have hi : twoTorusZeroDiffComplex.iCycles q =
        (twoTorusZeroDiffComplex.iCyclesIso q _ rfl rfl).hom :=
      (twoTorusZeroDiffComplex.iCyclesIso_hom q _ rfl rfl).symm
    rw [hi, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  let isoH := twoTorusZeroDiffComplex.XIsoHomologyOfDEqZero q rfl rfl
  have hcomm : isoH.hom ≫ homologyMap twoTorusFstProjChainMap q =
      twoTorusFstProjChainMap.f q ≫ isoH.hom := by
    dsimp [isoH]
    rw [XIsoHomologyOfDEqZero_hom, Category.assoc, homologyπ_naturality,
      ← Category.assoc, hcyc, Category.assoc]
  have hinj : Function.Injective (twoTorusFstProjChainMap.f q) := fun x y hxy ↦ by
    have hx := ConcreteCategory.congr_hom hcomm x
    have hy := ConcreteCategory.congr_hom hcomm y
    simp only [ConcreteCategory.comp_apply] at hx hy
    exact ((ConcreteCategory.isIso_iff_bijective isoH.hom).mp inferInstance).1
      (hbij.1 (hx.trans ((congrArg isoH.hom hxy).trans hy.symm)))
  have heq : twoTorusFstProjChainMap.f q ((0, 1) : ℤ × ℤ) =
      twoTorusFstProjChainMap.f q ((0, 0) : ℤ × ℤ) := rfl
  have h01 := congrArg Prod.snd (hinj heq)
  omega

/-- Negative witness: there exists a chain map on `twoTorusZeroDiffComplex` failing `QuasiIsoAt`. -/
theorem exists_not_quasiIsoAt_twoTorus (q : ℕ) :
    ∃ f : twoTorusZeroDiffComplex ⟶ twoTorusZeroDiffComplex, ¬ QuasiIsoAt f q :=
  ⟨twoTorusFstProjChainMap, not_quasiIsoAt_twoTorusFstProj q⟩

end HomologyDescent

/-! ### 4. Singular Euler Class Slant Product and Pullback Naturality -/

section SingularEulerSlant

open Bundle MonoidalCategory

-- Note: `TopCat.singularSlant` requires the coefficient ring `ℤ : Type 0` and the spaces `X, Y`
-- to lie in the same universe, fixing universe `0` throughout this section.

private lemma preadditiveIntLinear_eq_instLinear :
    (Linear.preadditiveIntLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) =
      ModuleCat.instLinear := by
  cases (Linear.preadditiveIntLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
  cases (ModuleCat.instLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
  congr
  funext X Y
  exact Subsingleton.elim _ _

/-- Small integral coefficient object `ModuleCat.of ℤ (ULift.{0} ℤ)` matching
`TauCeti.VectorBundleOrientation.eulerClass`. -/
abbrev uliftIntMod : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Integer multiplication pairing `ULift ℤ ⊗ ULift ℤ ⟶ ULift ℤ` in `ModuleCat.{0} ℤ`. -/
noncomputable def uliftIntMulHom : (uliftIntMod ⊗ uliftIntMod) ⟶ uliftIntMod :=
  ModuleCat.ofHom (TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun (a b : ULift.{0} ℤ) ↦ ULift.up (a.down * b.down))
      (fun a₁ a₂ b ↦ ULift.ext (add_mul a₁.down a₂.down b.down))
      (fun r a b ↦ ULift.ext (by simp [zsmul_eq_mul, mul_assoc]))
      (fun a b₁ b₂ ↦ ULift.ext (mul_add a.down b₁.down b₂.down))
      (fun r a b ↦ ULift.ext (by simp [zsmul_eq_mul, mul_left_comm]))))

/-- Action of `uliftIntMulHom` on pure tensors: $(a \otimes b) \mapsto \mathrm{up}(a.\mathrm{down}
\cdot b.\mathrm{down})$. -/
theorem uliftIntMulHom_tmul (a b : ULift.{0} ℤ) :
    uliftIntMulHom (a ⊗ₜ[ℤ] b) = ULift.up (a.down * b.down) := by
  rfl

private lemma eq_rec_symm_eq_rec_singular
    {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hL : L₁ = L₂)
    {B : TopCat.{0}} {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod B m) :
    hL.symm ▸ (hL ▸ c) = c := by
  subst hL
  rfl

private lemma eq_rec_singularCohomologyMap
    {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hL : L₁ = L₂)
    {B B' : TopCat.{0}} (f : B' ⟶ B) {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod B m) :
    hL ▸ (@TopCat.singularCohomologyMap _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod _ _ f m c) =
      @TopCat.singularCohomologyMap _ _ _ _ uliftIntMod ℤ _ L₂ uliftIntMod _ _ f m (hL ▸ c) := by
  subst hL
  rfl

private lemma eq_rec_zero
    {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hL : L₁ = L₂)
    {B : TopCat.{0}} {m : ℕ} :
    hL ▸ (0 : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod B m) = 0 := by
  subst hL
  rfl

private lemma eq_rec_add
    {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hL : L₁ = L₂)
    {B : TopCat.{0}} {m : ℕ}
    (c₁ c₂ : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod B m) :
    hL ▸ (c₁ + c₂) = (hL ▸ c₁) + (hL ▸ c₂) := by
  subst hL
  rfl

private lemma eq_rec_neg
    {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hL : L₁ = L₂)
    {B : TopCat.{0}} {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod B m) :
    hL ▸ (-c) = -(hL ▸ c) := by
  subst hL
  rfl

private lemma eq_rec_zsmul
    {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hL : L₁ = L₂)
    {B : TopCat.{0}} {m : ℕ} (a : ℤ)
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ L₁ uliftIntMod B m) :
    hL ▸ (a • c) = a • (hL ▸ c) := by
  subst hL
  rfl

/-- Transport of an integral singular cohomology class along the unique `Linear ℤ (ModuleCat ℤ)`
structure so it pairs directly with `TopCat.singularSlant`. -/
noncomputable def toModuleCatIntCohomology {B : TopCat.{0}} {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ Linear.preadditiveIntLinear
      uliftIntMod B m) :
    @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m :=
  preadditiveIntLinear_eq_instLinear ▸ c

/-- Inverse transport from `ModuleCat.instLinear` to standard `Linear.preadditiveIntLinear`
singular cohomology. -/
noncomputable def ofModuleCatIntCohomology {B : TopCat.{0}} {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m) :
    B.singularCohomology uliftIntMod ℤ uliftIntMod m :=
  preadditiveIntLinear_eq_instLinear.symm ▸ c

/-- Round-trip cancellation `ofModuleCatIntCohomology (toModuleCatIntCohomology c) = c`. -/
@[simp, grind =] theorem ofModuleCatIntCohomology_toModuleCatIntCohomology
    {B : TopCat.{0}} {m : ℕ} (c : B.singularCohomology uliftIntMod ℤ uliftIntMod m) :
    ofModuleCatIntCohomology (toModuleCatIntCohomology c) = c :=
  eq_rec_symm_eq_rec_singular preadditiveIntLinear_eq_instLinear c

/-- Round-trip cancellation `toModuleCatIntCohomology (ofModuleCatIntCohomology c) = c`. -/
@[simp, grind =] theorem toModuleCatIntCohomology_ofModuleCatIntCohomology
    {B : TopCat.{0}} {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m) :
    toModuleCatIntCohomology (ofModuleCatIntCohomology c) = c :=
  eq_rec_symm_eq_rec_singular preadditiveIntLinear_eq_instLinear.symm c

/-- `toModuleCatIntCohomology` commutes with singular cohomology pullback maps. -/
theorem toModuleCatIntCohomology_singularCohomologyMap {B B' : TopCat.{0}} (f : B' ⟶ B)
    {m : ℕ} (c : B.singularCohomology uliftIntMod ℤ uliftIntMod m) :
    toModuleCatIntCohomology (TopCat.singularCohomologyMap f m c) =
      @TopCat.singularCohomologyMap _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
        uliftIntMod _ _ f m (toModuleCatIntCohomology c) :=
  eq_rec_singularCohomologyMap preadditiveIntLinear_eq_instLinear f c

/-- `ofModuleCatIntCohomology` commutes with singular cohomology pullback maps. -/
theorem ofModuleCatIntCohomology_singularCohomologyMap {B B' : TopCat.{0}} (f : B' ⟶ B)
    {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m) :
    ofModuleCatIntCohomology
        (@TopCat.singularCohomologyMap _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
          uliftIntMod _ _ f m c) =
      TopCat.singularCohomologyMap f m (ofModuleCatIntCohomology c) :=
  eq_rec_singularCohomologyMap preadditiveIntLinear_eq_instLinear.symm f c

/-- `toModuleCatIntCohomology` preserves zero. -/
@[simp] theorem toModuleCatIntCohomology_zero {B : TopCat.{0}} {m : ℕ} :
    toModuleCatIntCohomology (0 : B.singularCohomology uliftIntMod ℤ uliftIntMod m) = 0 :=
  eq_rec_zero preadditiveIntLinear_eq_instLinear

/-- `toModuleCatIntCohomology` preserves addition. -/
@[simp] theorem toModuleCatIntCohomology_add {B : TopCat.{0}} {m : ℕ}
    (c₁ c₂ : B.singularCohomology uliftIntMod ℤ uliftIntMod m) :
    toModuleCatIntCohomology (c₁ + c₂) =
      toModuleCatIntCohomology c₁ + toModuleCatIntCohomology c₂ :=
  eq_rec_add preadditiveIntLinear_eq_instLinear c₁ c₂

/-- `toModuleCatIntCohomology` preserves negation. -/
@[simp] theorem toModuleCatIntCohomology_neg {B : TopCat.{0}} {m : ℕ}
    (c : B.singularCohomology uliftIntMod ℤ uliftIntMod m) :
    toModuleCatIntCohomology (-c) = -toModuleCatIntCohomology c :=
  eq_rec_neg preadditiveIntLinear_eq_instLinear c

/-- `toModuleCatIntCohomology` preserves $\mathbb{Z}$-scalar multiplication. -/
@[simp] theorem toModuleCatIntCohomology_zsmul {B : TopCat.{0}} {m : ℕ} (a : ℤ)
    (c : B.singularCohomology uliftIntMod ℤ uliftIntMod m) :
    toModuleCatIntCohomology (a • c) = a • toModuleCatIntCohomology c :=
  eq_rec_zsmul preadditiveIntLinear_eq_instLinear a c

/-- `ofModuleCatIntCohomology` preserves zero. -/
@[simp] theorem ofModuleCatIntCohomology_zero {B : TopCat.{0}} {m : ℕ} :
    ofModuleCatIntCohomology
        (0 : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
          uliftIntMod B m) = 0 :=
  eq_rec_zero preadditiveIntLinear_eq_instLinear.symm

/-- `ofModuleCatIntCohomology` preserves addition. -/
@[simp] theorem ofModuleCatIntCohomology_add {B : TopCat.{0}} {m : ℕ}
    (c₁ c₂ : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m) :
    ofModuleCatIntCohomology (c₁ + c₂) =
      ofModuleCatIntCohomology c₁ + ofModuleCatIntCohomology c₂ :=
  eq_rec_add preadditiveIntLinear_eq_instLinear.symm c₁ c₂

/-- `ofModuleCatIntCohomology` preserves negation. -/
@[simp] theorem ofModuleCatIntCohomology_neg {B : TopCat.{0}} {m : ℕ}
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m) :
    ofModuleCatIntCohomology (-c) = -ofModuleCatIntCohomology c :=
  eq_rec_neg preadditiveIntLinear_eq_instLinear.symm c

/-- `ofModuleCatIntCohomology` preserves $\mathbb{Z}$-scalar multiplication. -/
@[simp] theorem ofModuleCatIntCohomology_zsmul {B : TopCat.{0}} {m : ℕ} (a : ℤ)
    (c : @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
      uliftIntMod B m) :
    ofModuleCatIntCohomology (a • c) = a • ofModuleCatIntCohomology c :=
  eq_rec_zsmul preadditiveIntLinear_eq_instLinear.symm a c

/-- **Singular Euler Slant Naturality (`TopCat.singularSlant` form)**: for continuous maps
$\varphi : C(X', X)$ and $\psi : C(Y', Y)$ and an oriented rank-$(n + 1)$ real vector bundle
$(E, o)$ over $X \times Y$, slanting the pulled-back Euler class
`((o.pullback (φ.prodMap ψ)).eulerClass hF)` along $z \in H_p(X'; \mathbb{Z})$ ($p + q = n + 1$)
equals pulling back `o.eulerClass hF / φ_*(z)` along $\psi^*$. -/
theorem singularSlant_eulerClass_pullback
    {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1)))
    (hF : Module.finrank ℝ F = n + 1) (φ : C(X', X)) (ψ : C(Y', Y))
    (u : uliftIntMod ⊗ uliftIntMod ⟶ uliftIntMod) {p q : ℕ} (hpq : p + q = n + 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X')) :
    TopCat.singularSlant ℤ uliftIntMod (TopCat.of X') (TopCat.of Y') u p q (n + 1) hpq z
        (toModuleCatIntCohomology (B := TopCat.of X' ⊗ TopCat.of Y')
          ((o.pullback (φ.prodMap ψ)).eulerClass hF)) =
      @TopCat.singularCohomologyMap _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
        uliftIntMod _ _ (TopCat.ofHom ψ) q
        (TopCat.singularSlant ℤ uliftIntMod (TopCat.of X) (TopCat.of Y) u p q (n + 1) hpq
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).map
            (TopCat.ofHom φ) z)
          (toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) (o.eulerClass hF))) := by
  have h1 : toModuleCatIntCohomology (B := TopCat.of X' ⊗ TopCat.of Y')
      ((o.pullback (φ.prodMap ψ)).eulerClass hF) =
      @TopCat.singularCohomologyMap _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear
        uliftIntMod _ _ (TopCat.ofHom φ ⊗ₘ TopCat.ofHom ψ) (n + 1)
        (toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) (o.eulerClass hF)) := by
    rw [o.eulerClass_pullback hF (φ.prodMap ψ)]
    exact toModuleCatIntCohomology_singularCohomologyMap (TopCat.ofHom φ ⊗ₘ TopCat.ofHom ψ)
      (o.eulerClass hF)
  exact (congrArg _ h1).trans
    (TopCat.singularSlant_naturality uliftIntMod (TopCat.ofHom φ) (TopCat.ofHom ψ)
      u p q (n + 1) hpq z _)

/-- Singular Euler slant operation $z \mapsto e(E, o) / z \in H^q(Y; \mathbb{Z})$ ($p + q = n + 1$)
along `uliftIntMulHom`. -/
noncomputable def singularEulerSlant
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    {p q : ℕ} (hpq : p + q = n + 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X)) :
    (TopCat.of Y).singularCohomology uliftIntMod ℤ uliftIntMod q :=
  ofModuleCatIntCohomology
    (TopCat.singularSlant ℤ uliftIntMod (TopCat.of X) (TopCat.of Y) uliftIntMulHom p q
      (n + 1) hpq z (toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) (o.eulerClass hF)))

/-- Transporting `singularEulerSlant o hF hpq z` along `toModuleCatIntCohomology` recovers the
`TopCat.singularSlant` expression directly. -/
@[simp, grind =] theorem toModuleCatIntCohomology_singularEulerSlant
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    {p q : ℕ} (hpq : p + q = n + 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X)) :
    toModuleCatIntCohomology (singularEulerSlant o hF hpq z) =
      TopCat.singularSlant ℤ uliftIntMod (TopCat.of X) (TopCat.of Y) uliftIntMulHom p q
        (n + 1) hpq z
        (toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) (o.eulerClass hF)) :=
  toModuleCatIntCohomology_ofModuleCatIntCohomology _

/-- `singularEulerSlant` vanishes on the zero homology class. -/
@[simp] theorem singularEulerSlant_zero
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    {p q : ℕ} (hpq : p + q = n + 1) :
    singularEulerSlant o hF hpq (0 :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X)) =
      0 := by
  simp [singularEulerSlant]

/-- `singularEulerSlant` is additive in the homology class `z`. -/
theorem singularEulerSlant_add
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    {p q : ℕ} (hpq : p + q = n + 1)
    (z₁ z₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj
      (TopCat.of X)) :
    singularEulerSlant o hF hpq (z₁ + z₂) =
      singularEulerSlant o hF hpq z₁ + singularEulerSlant o hF hpq z₂ := by
  simp [singularEulerSlant, map_add]

/-- `singularEulerSlant` commutes with $\mathbb{Z}$-scalar multiplication in `z`. -/
theorem singularEulerSlant_zsmul
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    {p q : ℕ} (hpq : p + q = n + 1) (a : ℤ)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X)) :
    singularEulerSlant o hF hpq (a • z) = a • singularEulerSlant o hF hpq z := by
  let ev :
      (@TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear uliftIntMod
          (TopCat.of X ⊗ TopCat.of Y) (n + 1) →ₗ[ℤ]
        @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear uliftIntMod
          (TopCat.of Y) q) →+
      @TopCat.singularCohomology _ _ _ _ uliftIntMod ℤ _ ModuleCat.instLinear uliftIntMod
        (TopCat.of Y) q :=
    { toFun := fun f ↦
        f (toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) (o.eulerClass hF))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  rw [singularEulerSlant, map_zsmul]
  exact (congrArg ofModuleCatIntCohomology (ev.map_zsmul a _)).trans
    (ofModuleCatIntCohomology_zsmul a _)

/-- Reversing the orientation negates the singular Euler slant product:
`singularEulerSlant (-o) hF hpq z = -singularEulerSlant o hF hpq z`. -/
@[simp] theorem singularEulerSlant_neg
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    {p q : ℕ} (hpq : p + q = n + 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X)) :
    singularEulerSlant (-o) hF hpq z = -singularEulerSlant o hF hpq z := by
  have hneg : toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) ((-o).eulerClass hF) =
      -toModuleCatIntCohomology (B := TopCat.of X ⊗ TopCat.of Y) (o.eulerClass hF) := by
    rw [o.eulerClass_neg hF]
    exact toModuleCatIntCohomology_neg (B := TopCat.of (X × Y)) (o.eulerClass hF)
  rw [singularEulerSlant, hneg, map_neg, ofModuleCatIntCohomology_neg]
  rfl

/-- **Singular Euler Slant Pullback Formula**:
$e((\varphi \times \psi)^* E, (\varphi \times \psi)^* o) / z = \psi^*(e(E, o) / \varphi_*(z))$ in
$H^q(Y'; \mathbb{Z})$. -/
theorem singularEulerSlant_pullback
    {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X × Y → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
    (o : TauCeti.VectorBundleOrientation F E (Fin (n + 1))) (hF : Module.finrank ℝ F = n + 1)
    (φ : C(X', X)) (ψ : C(Y', Y)) {p q : ℕ} (hpq : p + q = n + 1)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).obj (TopCat.of X')) :
    singularEulerSlant (o.pullback (φ.prodMap ψ)) hF hpq z =
      TopCat.singularCohomologyMap (TopCat.ofHom ψ) q
        (singularEulerSlant o hF hpq
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj uliftIntMod).map
            (TopCat.ofHom φ) z)) := by
  dsimp only [singularEulerSlant]
  rw [singularSlant_eulerClass_pullback o hF φ ψ uliftIntMulHom hpq z]
  exact ofModuleCatIntCohomology_singularCohomologyMap (TopCat.ofHom ψ) _

end SingularEulerSlant

end PaperLib.AlgebraicTopology.CharacteristicClass
