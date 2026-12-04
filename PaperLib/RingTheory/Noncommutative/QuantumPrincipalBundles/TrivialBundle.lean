module

public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Adjoint
public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Canonical

import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic

/-!
# Trivial Quantum Principal Bundles, Coinvariant Recovery, and Group-Algebra Witnesses

For an `R`-bialgebra `H` and a unital `R`-algebra `B₀` over a commutative semiring `R` (with zero
commutativity or flatness hypotheses on `B₀` or `H`), this module equips the tensor product algebra
`B₀ ⊗[R] H` with its cofree right `H`-comodule algebra structure (`trivialBundle`), recovers the
coinvariant subalgebra as the image of `Algebra.TensorProduct.includeLeft` via `counitRight`,
proves balanced Hopf-Galois bijectivity over Hopf algebras via the explicit trivial connection map,
and contrasts group-algebra Hopf bundles over `MonoidAlgebra R G` with non-principal trivial
coactions.

## Main declarations

- `TauCeti.ComoduleAlgebra.trivialBundle`: the cofree right `H`-comodule algebra structure on
  `B₀ ⊗[R] H`, with `toComodule_trivialBundle`, `trivialBundle_coact`, `trivialBundle_coact_tmul`,
  `coact_includeRight_trivialBundle`, and `includeLeft_mem_coinvariants_trivialBundle`.
- `TauCeti.ComoduleAlgebra.counitRight_includeLeft`,
  `TauCeti.ComoduleAlgebra.injective_includeLeft_of_bialgebra`,
  `TauCeti.ComoduleAlgebra.mem_coinvariants_trivialBundle_iff`,
  `TauCeti.ComoduleAlgebra.range_includeLeft_eq_coinvariants_trivialBundle`,
  `TauCeti.ComoduleAlgebra.trivialBundleCoinvariantsEquiv`: flatness-free coinvariant recovery
  `B₀ ≃ₐ[R] coinvariants R H (B₀ ⊗[R] H)` with inverse `counitRight R H B₀`.
- `TauCeti.ComoduleAlgebra.trivialConnectionMap`,
  `TauCeti.ComoduleAlgebra.hasSurjectiveCanonicalMap_trivialBundle`,
  `TauCeti.ComoduleAlgebra.trivialBundleBalancedInverse`,
  `TauCeti.ComoduleAlgebra.trivialBundleBalancedCanonicalEquiv`,
  `TauCeti.ComoduleAlgebra.isBalancedHopfGalois_trivialBundle`,
  `TauCeti.ComoduleAlgebra.translationMap_trivialBundle_apply`: the trivial connection map
  `h ↦ (ι₂ ⊗ ι₂) ((S ⊗ id) (Δ h))`, surjectivity of `totalCanonicalMap`, explicit left
  `(B₀ ⊗[R] H)`-linear inverse to `balancedCanonicalMap`, balanced Hopf-Galois bijectivity, and
  translation map formula without flatness or bijective-antipode hypotheses.
- `TauCeti.ComoduleAlgebra.antipode_antipode_monoidAlgebra`,
  `TauCeti.ComoduleAlgebra.bijective_antipode_monoidAlgebra`,
  `TauCeti.ComoduleAlgebra.nontrivial_trivialBundle_monoidAlgebra`,
  `TauCeti.ComoduleAlgebra.nontrivial_augmentationSubmodule_monoidAlgebra`,
  `TauCeti.ComoduleAlgebra.augmentationSubmodule_monoidAlgebra_ne_bot`: involutive bijectivity of
  the group-algebra antipode and nontriviality witnesses for `B₀ ⊗[R] MonoidAlgebra R G` and
  `Comodule.augmentationSubmodule R (MonoidAlgebra R G)`.
- `TauCeti.ComoduleAlgebra.mem_coinvariants_trivial`,
  `TauCeti.ComoduleAlgebra.coinvariants_trivial_eq_top`,
  `TauCeti.ComoduleAlgebra.totalCanonicalMap_trivial_tmul`,
  `TauCeti.ComoduleAlgebra.totalCanonicalMap_trivial_eq_mul_tmul_one`,
  `TauCeti.ComoduleAlgebra.one_tmul_single_notMem_range_totalCanonicalMap_trivial`,
  `TauCeti.ComoduleAlgebra.not_hasSurjectiveCanonicalMap_trivial_monoidAlgebra`,
  `TauCeti.ComoduleAlgebra.not_isBalancedHopfGalois_trivial_monoidAlgebra`: full coinvariants and
  degenerate canonical map of `ComoduleAlgebra.trivial`, yielding non-principal witnesses over
  nontrivial group algebras.
-/

public section

open scoped TensorProduct Coalgebra

namespace TauCeti.ComoduleAlgebra

/-! ### Trivial quantum principal bundles and flatness-free coinvariants -/

section TrivialBundle

variable (R H B₀ : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring B₀]
  [Algebra R B₀]

/-- The **trivial quantum principal bundle** `B₀ ⊗[R] H` over a unital `R`-algebra `B₀` and an
`R`-bialgebra `H`, equipped with the cofree right `H`-coaction
`b ⊗ₜ[R] h ↦ (TensorProduct.assoc R B₀ H H).symm (b ⊗ₜ[R] Δ h)`.

Deliberately defined as an `@[instance_reducible]` definition rather than a global instance,
matching `TauCeti.Comodule.cofree` and `TauCeti.ComoduleAlgebra.baseChange`. -/
@[instance_reducible]
noncomputable def trivialBundle : ComoduleAlgebra R H (B₀ ⊗[R] H) where
  toComodule := Comodule.cofree R H B₀
  coact_one := by
    change Comodule.cofreeCoact R H B₀ 1 = 1
    rw [Algebra.TensorProduct.one_def, Comodule.cofreeCoact_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.assoc_symm_tmul]
    rfl
  coact_mul x y := by
    change Comodule.cofreeCoact R H B₀ (x * y) =
      Comodule.cofreeCoact R H B₀ x * Comodule.cofreeCoact R H B₀ y
    induction x using TensorProduct.inductionOn with
    | tmul b₁ h₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₂ h₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Comodule.cofreeCoact_tmul,
          Comodule.cofreeCoact_tmul, Comodule.cofreeCoact_tmul, Bialgebra.comul_mul]
        have hmul : ∀ (u v : H ⊗[R] H),
            (TensorProduct.assoc R B₀ H H).symm ((b₁ * b₂) ⊗ₜ[R] (u * v)) =
              (TensorProduct.assoc R B₀ H H).symm (b₁ ⊗ₜ[R] u) *
                (TensorProduct.assoc R B₀ H H).symm (b₂ ⊗ₜ[R] v) := by
          intro u v
          induction u using TensorProduct.inductionOn with
          | tmul p₁ q₁ =>
            induction v using TensorProduct.inductionOn with
            | tmul p₂ q₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
            | add s t hs ht => simp [mul_add, TensorProduct.tmul_add, hs, ht]
          | add s t hs ht => simp [add_mul, TensorProduct.tmul_add, hs, ht]
        exact hmul _ _
      | add s t hs ht => simp [mul_add, hs, ht]
    | add s t hs ht => simp [add_mul, hs, ht]

/-- The underlying right `H`-comodule of `trivialBundle R H B₀` is `Comodule.cofree R H B₀`. -/
theorem toComodule_trivialBundle :
    (trivialBundle R H B₀).toComodule = Comodule.cofree R H B₀ :=
  (rfl)

/-- The coaction of `trivialBundle R H B₀` is `Comodule.cofreeCoact R H B₀`. -/
theorem trivialBundle_coact :
    (let _ := trivialBundle R H B₀;
      Comodule.coact (R := R) (C := H) (M := B₀ ⊗[R] H)) =
      Comodule.cofreeCoact R H B₀ :=
  (rfl)

variable {R H B₀}

/-- On pure tensors `b ⊗ₜ[R] h`, the coaction of `trivialBundle R H B₀` applies comultiplication
to the right factor and reassociates. -/
@[simp, grind =]
theorem trivialBundle_coact_tmul (b : B₀) (h : H) :
    (let _ := trivialBundle R H B₀;
      Comodule.coact (R := R) (C := H) (b ⊗ₜ[R] h)) =
      (TensorProduct.assoc R B₀ H H).symm (b ⊗ₜ[R] Coalgebra.comul (R := R) h) :=
  Comodule.cofreeCoact_tmul b h

/-- The right-factor algebra inclusion `H →ₐ[R] B₀ ⊗[R] H` is right `H`-colinear with respect to
`trivialBundle R H B₀` and the regular comodule on `H`. -/
theorem coact_includeRight_trivialBundle (h : H) :
    (let _ := trivialBundle R H B₀;
      Comodule.coact (R := R) (C := H)
        ((Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H) h)) =
      (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap.rTensor H
        (Coalgebra.comul (R := R) h) := by
  let _ := trivialBundle R H B₀
  rw [Algebra.TensorProduct.includeRight_apply]
  change Comodule.cofreeCoact R H B₀ (1 ⊗ₜ[R] h) =
    (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap.rTensor H
      (Coalgebra.comul (R := R) h)
  rw [Comodule.cofreeCoact_tmul]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul p q => simp
  | add s t hs ht => simp [TensorProduct.tmul_add, hs, ht]

/-- Every element in the image of the left-factor algebra inclusion `B₀ →ₐ[R] B₀ ⊗[R] H` is
coinvariant in `trivialBundle R H B₀`. -/
theorem includeLeft_mem_coinvariants_trivialBundle (b : B₀) :
    let _ := trivialBundle R H B₀
    (Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H) b ∈
      coinvariants R H (B₀ ⊗[R] H) := by
  let _ := trivialBundle R H B₀
  rw [mem_coinvariants, Algebra.TensorProduct.includeLeft_apply]
  change Comodule.cofreeCoact R H B₀ (b ⊗ₜ[R] 1) = (b ⊗ₜ[R] 1) ⊗ₜ[R] 1
  rw [Comodule.cofreeCoact_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.assoc_symm_tmul]

/-- The right-counit contraction `counitRight R H B₀` retracts `Algebra.TensorProduct.includeLeft`
without any flatness assumption on `B₀` or `H`. -/
@[grind =]
theorem counitRight_includeLeft (b : B₀) :
    counitRight R H B₀ ((Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H) b) = b := by
  rw [Algebra.TensorProduct.includeLeft_apply, counitRight_tmul_one]

/-- Over any `R`-bialgebra `H`, the first-factor algebra inclusion `B₀ →ₐ[R] B₀ ⊗[R] H` is
injective without any flatness hypothesis. -/
theorem injective_includeLeft_of_bialgebra :
    Function.Injective (Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H) :=
  Function.LeftInverse.injective (counitRight_includeLeft (R := R) (H := H) (B₀ := B₀))

/-- Flatness-free characterization of coinvariants in `trivialBundle R H B₀`: an element
`u : B₀ ⊗[R] H` is coinvariant if and only if it equals `includeLeft (counitRight R H B₀ u)`. -/
@[grind =]
theorem mem_coinvariants_trivialBundle_iff {u : B₀ ⊗[R] H} :
    (let _ := trivialBundle R H B₀; u ∈ coinvariants R H (B₀ ⊗[R] H)) ↔
      (Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H) (counitRight R H B₀ u) = u := by
  let _ := trivialBundle R H B₀
  refine ⟨fun hu ↦ ?_,
    fun hu ↦ hu ▸ includeLeft_mem_coinvariants_trivialBundle (counitRight R H B₀ u)⟩
  rw [mem_coinvariants] at hu
  let E : (B₀ ⊗[R] H) ⊗[R] H →ₗ[R] B₀ ⊗[R] H :=
    ((counitRight R H B₀).restrictScalars R).rTensor H
  have hE_coact : ∀ v : B₀ ⊗[R] H, E (Comodule.coact (R := R) (C := H) v) = v := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul b h =>
      change ((counitRight R H B₀).restrictScalars R).rTensor H
        ((TensorProduct.assoc R B₀ H H).symm (b ⊗ₜ[R] Coalgebra.comul (R := R) h)) = b ⊗ₜ[R] h
      have key : ∀ z : H ⊗[R] H,
          ((counitRight R H B₀).restrictScalars R).rTensor H
            ((TensorProduct.assoc R B₀ H H).symm (b ⊗ₜ[R] z)) =
            b ⊗ₜ[R] TensorProduct.lid R H ((Coalgebra.counit (R := R)).rTensor H z) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul p q => simp [TensorProduct.smul_tmul]
        | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      rw [key, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
    | add s t hs ht => rw [map_add, map_add, hs, ht]
  have hEu := congrArg E hu
  rw [hE_coact u] at hEu
  exact hEu.symm

variable (R H B₀) in
/-- Over any commutative semiring `R`, `R`-bialgebra `H`, and `R`-algebra `B₀`, the coinvariants
of `trivialBundle R H B₀` are precisely the range of `Algebra.TensorProduct.includeLeft`. -/
theorem range_includeLeft_eq_coinvariants_trivialBundle :
    (let _ := trivialBundle R H B₀;
      (Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H).range =
        coinvariants R H (B₀ ⊗[R] H)) := by
  let _ := trivialBundle R H B₀
  ext u
  rw [AlgHom.mem_range]
  refine ⟨?_, fun hu ↦ ⟨counitRight R H B₀ u,
    (mem_coinvariants_trivialBundle_iff (R := R) (H := H) (B₀ := B₀)).mp hu⟩⟩
  rintro ⟨b, rfl⟩
  exact includeLeft_mem_coinvariants_trivialBundle b

variable (R H B₀) in
/-- Auxiliary `R`-algebra homomorphism `coinvariants R H (B₀ ⊗[R] H) →ₐ[R] B₀` given by
restricting `counitRight R H B₀` to coinvariant elements. -/
private noncomputable def counitRightCoinvariantsAlgHom :
    let _ := trivialBundle R H B₀
    coinvariants R H (B₀ ⊗[R] H) →ₐ[R] B₀ :=
  let _ := trivialBundle R H B₀
  { toFun u := counitRight R H B₀ u.1
    map_one' := counitRight_includeLeft (R := R) (H := H) (B₀ := B₀) 1
    map_mul' u v := by
      have hu := (mem_coinvariants_trivialBundle_iff (R := R) (H := H) (B₀ := B₀)).mp u.2
      have hv := (mem_coinvariants_trivialBundle_iff (R := R) (H := H) (B₀ := B₀)).mp v.2
      change counitRight R H B₀ (u.1 * v.1) = counitRight R H B₀ u.1 * counitRight R H B₀ v.1
      conv_lhs => rw [← hu, ← hv, ← map_mul]
      exact counitRight_includeLeft _
    map_zero' := map_zero _
    map_add' u v := map_add (counitRight R H B₀) u.1 v.1
    commutes' r := by
      change counitRight R H B₀ (algebraMap R (B₀ ⊗[R] H) r) = algebraMap R B₀ r
      rw [Algebra.TensorProduct.algebraMap_apply,
        ← Algebra.TensorProduct.includeLeft_apply (S := R), counitRight_includeLeft] }

variable (R H B₀) in
/-- Flatness-free `R`-algebra equivalence `B₀ ≃ₐ[R] coinvariants R H (B₀ ⊗[R] H)` sending `b` to
`b ⊗ₜ[R] 1` with explicit inverse `u ↦ counitRight R H B₀ u.1`. -/
noncomputable def trivialBundleCoinvariantsEquiv :
    let _ := trivialBundle R H B₀
    B₀ ≃ₐ[R] coinvariants R H (B₀ ⊗[R] H) :=
  let _ := trivialBundle R H B₀
  AlgEquiv.ofAlgHom
    ((Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H).codRestrict
      (coinvariants R H (B₀ ⊗[R] H)) includeLeft_mem_coinvariants_trivialBundle)
    (counitRightCoinvariantsAlgHom R H B₀)
    (AlgHom.ext fun u ↦ Subtype.ext <|
      (mem_coinvariants_trivialBundle_iff (R := R) (H := H) (B₀ := B₀)).mp u.2)
    (AlgHom.ext fun b ↦ counitRight_includeLeft b)

variable (R H B₀) in
/-- Definitional characterization of the forward `R`-algebra homomorphism underlying
`trivialBundleCoinvariantsEquiv`. -/
theorem trivialBundleCoinvariantsEquiv_def :
    (let _ := trivialBundle R H B₀;
      (trivialBundleCoinvariantsEquiv R H B₀).toAlgHom) =
      (let _ := trivialBundle R H B₀;
        (Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H).codRestrict
          (coinvariants R H (B₀ ⊗[R] H)) includeLeft_mem_coinvariants_trivialBundle) :=
  (rfl)

/-- Evaluation of `trivialBundleCoinvariantsEquiv R H B₀` coerced to `B₀ ⊗[R] H`. -/
@[simp, grind =]
theorem coe_trivialBundleCoinvariantsEquiv_apply (b : B₀) :
    (let _ := trivialBundle R H B₀;
      (trivialBundleCoinvariantsEquiv R H B₀ b : B₀ ⊗[R] H)) = b ⊗ₜ[R] 1 :=
  (rfl)

/-- Evaluation of the inverse of `trivialBundleCoinvariantsEquiv R H B₀` via `counitRight`. -/
@[simp, grind =]
theorem trivialBundleCoinvariantsEquiv_symm_apply
    (u : let _ := trivialBundle R H B₀; coinvariants R H (B₀ ⊗[R] H)) :
    (let _ := trivialBundle R H B₀;
      (trivialBundleCoinvariantsEquiv R H B₀).symm u) = counitRight R H B₀ u.1 :=
  (rfl)

end TrivialBundle

/-! ### Trivial connection map and balanced Hopf-Galois bijectivity -/

section TrivialConnectionSemiring

variable (R H B₀ : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Semiring B₀]
  [Algebra R B₀]

/-- The **trivial connection map** `H →ₗ[R] (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)` on a trivial bundle over
a Hopf algebra `H`, sending `h` to `(includeRight ⊗ includeRight) ((S ⊗ id) (Δ h))`. -/
noncomputable def trivialConnectionMap : H →ₗ[R] (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H) :=
  TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
      (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap ∘ₗ
    (HopfAlgebra.antipode R).rTensor H ∘ₗ Coalgebra.comul (R := R)

/-- Definitional unfolding of `trivialConnectionMap`. -/
theorem trivialConnectionMap_def :
    trivialConnectionMap R H B₀ =
      TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
          (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap ∘ₗ
        (HopfAlgebra.antipode R).rTensor H ∘ₗ Coalgebra.comul (R := R) :=
  (rfl)

variable {R H B₀}

/-- Pointwise evaluation of `trivialConnectionMap R H B₀`. -/
theorem trivialConnectionMap_apply (h : H) :
    trivialConnectionMap R H B₀ h =
      TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
        (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
        ((HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) h)) :=
  (rfl)

/-- `trivialConnectionMap R H B₀` is unital, sending `1 : H` to `1 ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem trivialConnectionMap_one :
    trivialConnectionMap R H B₀ 1 = (1 : B₀ ⊗[R] H) ⊗ₜ[R] (1 : B₀ ⊗[R] H) := by
  rw [trivialConnectionMap_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    LinearMap.rTensor_tmul, HopfAlgebra.antipode_one, TensorProduct.map_tmul]
  simp [Algebra.TensorProduct.one_def]

/-- Multiplying the two tensor legs of `trivialConnectionMap R H B₀ h` yields the scalar
`algebraMap R (B₀ ⊗[R] H) (counit h)`. -/
@[simp, grind =]
theorem mul_trivialConnectionMap (h : H) :
    LinearMap.mul' R (B₀ ⊗[R] H) (trivialConnectionMap R H B₀ h) =
      algebraMap R (B₀ ⊗[R] H) (Coalgebra.counit (R := R) h) := by
  have hmul :
      LinearMap.mul' R (B₀ ⊗[R] H) ∘ₗ
          TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
            (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap =
        (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap ∘ₗ
          LinearMap.mul' R H :=
    TensorProduct.ext' fun x y ↦ by simp
  have hcomp := LinearMap.congr_fun hmul
    ((HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) h))
  rw [trivialConnectionMap_apply]
  simpa only [LinearMap.comp_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply,
    AlgHom.toLinearMap_apply, AlgHom.commutes] using hcomp

/-- `trivialConnectionMap R H B₀` splits `totalCanonicalMap` along `1 ⊗ₜ[R] ·`:
`totalCanonicalMap R H (B₀ ⊗[R] H) (trivialConnectionMap R H B₀ h) = 1 ⊗ₜ[R] h`. -/
@[simp, grind =]
theorem totalCanonicalMap_trivialConnectionMap (h : H) :
    (let _ := trivialBundle R H B₀;
      totalCanonicalMap R H (B₀ ⊗[R] H) (trivialConnectionMap R H B₀ h)) =
      (1 : B₀ ⊗[R] H) ⊗ₜ[R] h := by
  let _ := trivialBundle R H B₀
  have hmap :
      (totalCanonicalMap R H (B₀ ⊗[R] H)).restrictScalars R ∘ₗ
          TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
            (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap =
        (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap.rTensor H ∘ₗ
          (totalCanonicalMap R H H).restrictScalars R := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, totalCanonicalMap_tmul, Comodule.instSelf_coact]
    change (((1 : B₀) ⊗ₜ[R] x) ⊗ₜ[R] (1 : H)) *
        Comodule.cofreeCoact R H B₀ ((1 : B₀) ⊗ₜ[R] y) =
      (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap.rTensor H
        ((x ⊗ₜ[R] (1 : H)) * Coalgebra.comul (R := R) y)
    rw [Comodule.cofreeCoact_tmul]
    induction Coalgebra.comul (R := R) y using TensorProduct.inductionOn with
    | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add s t hs ht =>
      simp only [TensorProduct.tmul_add, map_add, mul_add] at hs ht ⊢
      rw [hs, ht]
  have hcomp := LinearMap.congr_fun hmap
    ((HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) h))
  have hself :
      totalCanonicalMap R H H ((HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) h)) =
        (1 : H) ⊗ₜ[R] h := by
    rw [← regularCanonicalEquiv_apply]
    have hsymm :
        (HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) h) =
          (regularCanonicalEquiv R H).symm ((1 : H) ⊗ₜ[R] h) := by
      rw [regularCanonicalEquiv_symm_tmul, ← Algebra.TensorProduct.one_def, one_mul,
        LinearMap.rTensor_def]
    rw [hsymm, LinearEquiv.apply_symm_apply]
  rw [trivialConnectionMap_apply]
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hself, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.one_def] using hcomp

/-- Over any Hopf algebra `H` over a commutative semiring `R` and any `R`-algebra `B₀`, the trivial
bundle `B₀ ⊗[R] H` has surjective total canonical map without flatness or bijective-antipode
assumptions. -/
theorem hasSurjectiveCanonicalMap_trivialBundle :
    let _ := trivialBundle R H B₀
    HasSurjectiveCanonicalMap R H (B₀ ⊗[R] H) := by
  let _ := trivialBundle R H B₀
  rw [hasSurjectiveCanonicalMap_iff]
  let liftMap : (B₀ ⊗[R] H) ⊗[R] H →ₗ[B₀ ⊗[R] H] (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H) :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton (B₀ ⊗[R] H)
        (H →ₗ[R] (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) (trivialConnectionMap R H B₀))
  have hcomp : totalCanonicalMap R H (B₀ ⊗[R] H) ∘ₗ liftMap = LinearMap.id := by
    refine TensorProduct.AlgebraTensorModule.ext fun a h ↦ ?_
    change totalCanonicalMap R H (B₀ ⊗[R] H) (a • trivialConnectionMap R H B₀ h) = a ⊗ₜ[R] h
    rw [map_smul]
    have hc := totalCanonicalMap_trivialConnectionMap (R := R) (H := H) (B₀ := B₀) h
    change a • (let _ := trivialBundle R H B₀;
      totalCanonicalMap R H (B₀ ⊗[R] H) (trivialConnectionMap R H B₀ h)) = a ⊗ₜ[R] h
    rw [hc]
    simp [TensorProduct.smul_tmul']
  exact fun w ↦ ⟨liftMap w, LinearMap.congr_fun hcomp w⟩

end TrivialConnectionSemiring

section TrivialConnectionRing

variable (R H B₀ : Type*) [CommRing R] [Ring H] [HopfAlgebra R H] [Ring B₀] [Algebra R B₀]

/-- Explicit left `(B₀ ⊗[R] H)`-linear inverse to `balancedCanonicalMap R H (B₀ ⊗[R] H)` on the
trivial bundle, sending `a ⊗ₜ[R] h` to the balanced quotient class of
`a • trivialConnectionMap R H B₀ h`. -/
noncomputable def trivialBundleBalancedInverse :
    let _ := trivialBundle R H B₀
    (B₀ ⊗[R] H) ⊗[R] H →ₗ[B₀ ⊗[R] H]
      (((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)) :=
  let _ := trivialBundle R H B₀
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton (B₀ ⊗[R] H)
      (H →ₗ[R] (((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)))
      (((balancingSubmodule R H (B₀ ⊗[R] H)).mkQ.restrictScalars R) ∘ₗ
        trivialConnectionMap R H B₀))

/-- Definitional unfolding of `trivialBundleBalancedInverse` via
`TensorProduct.AlgebraTensorModule.lift`. -/
theorem trivialBundleBalancedInverse_def :
    (let _ := trivialBundle R H B₀; trivialBundleBalancedInverse R H B₀) =
      (let _ := trivialBundle R H B₀;
        TensorProduct.AlgebraTensorModule.lift
          (LinearMap.toSpanSingleton (B₀ ⊗[R] H)
            (H →ₗ[R] (((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)))
            (((balancingSubmodule R H (B₀ ⊗[R] H)).mkQ.restrictScalars R) ∘ₗ
              trivialConnectionMap R H B₀))) :=
  (rfl)

variable {R H B₀}

/-- On pure tensors `a ⊗ₜ[R] h`, `trivialBundleBalancedInverse R H B₀` returns the balanced
quotient class of `a • trivialConnectionMap R H B₀ h`. -/
@[simp, grind =]
theorem trivialBundleBalancedInverse_tmul (a : B₀ ⊗[R] H) (h : H) :
    (let _ := trivialBundle R H B₀;
      trivialBundleBalancedInverse R H B₀ (a ⊗ₜ[R] h)) =
      (let _ := trivialBundle R H B₀;
        Submodule.Quotient.mk
          ((a • trivialConnectionMap R H B₀ h : (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)))) :=
  (rfl)

variable (R H B₀)

/-- `trivialBundleBalancedInverse R H B₀` is a right inverse to
`balancedCanonicalMap R H (B₀ ⊗[R] H)`. -/
theorem balancedCanonicalMap_comp_trivialBundleBalancedInverse :
    (let _ := trivialBundle R H B₀;
      balancedCanonicalMap R H (B₀ ⊗[R] H) ∘ₗ trivialBundleBalancedInverse R H B₀) =
      LinearMap.id := by
  let _ := trivialBundle R H B₀
  refine TensorProduct.AlgebraTensorModule.ext fun a h ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change balancedCanonicalMap R H (B₀ ⊗[R] H)
      (Submodule.Quotient.mk (a • trivialConnectionMap R H B₀ h)) = a ⊗ₜ[R] h
  rw [balancedCanonicalMap_mk, map_smul]
  have hcan := totalCanonicalMap_trivialConnectionMap (R := R) (H := H) (B₀ := B₀) h
  change a • (let _ := trivialBundle R H B₀;
    totalCanonicalMap R H (B₀ ⊗[R] H) (trivialConnectionMap R H B₀ h)) = a ⊗ₜ[R] h
  rw [hcan]
  simp [TensorProduct.smul_tmul']

/-- `trivialBundleBalancedInverse R H B₀` is a left inverse to
`balancedCanonicalMap R H (B₀ ⊗[R] H)`, proved via middle-coinvariant balancing of
`Algebra.TensorProduct.includeLeft b` without flatness or bijective-antipode assumptions. -/
theorem trivialBundleBalancedInverse_comp_balancedCanonicalMap :
    (let _ := trivialBundle R H B₀;
      trivialBundleBalancedInverse R H B₀ ∘ₗ balancedCanonicalMap R H (B₀ ⊗[R] H)) =
      LinearMap.id := by
  let _ := trivialBundle R H B₀
  refine (balancingSubmodule R H (B₀ ⊗[R] H)).linearMap_qext ?_
  rw [LinearMap.comp_assoc, balancedCanonicalMap_mkQ, LinearMap.id_comp]
  refine TensorProduct.AlgebraTensorModule.ext fun a u ↦ ?_
  have honetmul :
      trivialBundleBalancedInverse R H B₀
        (totalCanonicalMap R H (B₀ ⊗[R] H) ((1 : B₀ ⊗[R] H) ⊗ₜ[R] u)) =
      (balancingSubmodule R H (B₀ ⊗[R] H)).mkQ ((1 : B₀ ⊗[R] H) ⊗ₜ[R] u) := by
    rw [totalCanonicalMap_one_tmul]
    induction u using TensorProduct.inductionOn with
    | tmul b h =>
      change trivialBundleBalancedInverse R H B₀
          (Comodule.cofreeCoact R H B₀ (b ⊗ₜ[R] h)) =
        Submodule.Quotient.mk ((1 : B₀ ⊗[R] H) ⊗ₜ[R] (b ⊗ₜ[R] h))
      rw [Comodule.cofreeCoact_tmul]
      let Ψ : H ⊗[R] H →ₗ[R] (B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H) :=
        TensorProduct.map
          ((LinearMap.mulLeft R ((Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H) b)) ∘ₗ
            (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap)
          (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
      have hΨ : ∀ z : H ⊗[R] H,
          trivialBundleBalancedInverse R H B₀
            ((TensorProduct.assoc R B₀ H H).symm (b ⊗ₜ[R] z)) =
          Submodule.Quotient.mk (Ψ ((regularCanonicalEquiv R H).symm z)) := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul k m =>
          have hstep : ∀ w : H ⊗[R] H,
              (Submodule.Quotient.mk
                ((b ⊗ₜ[R] k) •
                  TensorProduct.map
                    (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap
                    (Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H).toLinearMap w) :
                ((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)) =
              Submodule.Quotient.mk (Ψ ((k ⊗ₜ[R] (1 : H)) * w)) := by
            intro w
            congr 1
            induction w using TensorProduct.inductionOn with
            | tmul p q =>
              simp [Ψ, TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]
            | add s t hs ht =>
              rw [map_add, smul_add, mul_add, map_add, hs, ht]
          simpa only [TensorProduct.assoc_symm_tmul, trivialBundleBalancedInverse_tmul,
            trivialConnectionMap_apply, LinearMap.rTensor_def, regularCanonicalEquiv_symm_tmul]
            using hstep ((HopfAlgebra.antipode R).rTensor H (Coalgebra.comul (R := R) m))
        | add s t hs ht =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add,
            Submodule.Quotient.mk_add, hs, ht]
      rw [hΨ]
      have hreg : (regularCanonicalEquiv R H).symm (Coalgebra.comul (R := R) h) =
          (1 : H) ⊗ₜ[R] h := by
        apply (regularCanonicalEquiv R H).injective
        rw [LinearEquiv.apply_symm_apply, regularCanonicalEquiv_tmul,
          ← Algebra.TensorProduct.one_def, one_mul]
      rw [hreg]
      change Submodule.Quotient.mk
          (((Algebra.TensorProduct.includeLeft : B₀ →ₐ[R] B₀ ⊗[R] H) b * 1) ⊗ₜ[R]
            ((Algebra.TensorProduct.includeRight : H →ₐ[R] B₀ ⊗[R] H) h)) =
        Submodule.Quotient.mk ((1 : B₀ ⊗[R] H) ⊗ₜ[R] (b ⊗ₜ[R] h))
      rw [mul_one,
        mk_coinvariant_tmul_eq (includeLeft_mem_coinvariants_trivialBundle b)]
      congr 2
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add s t hs ht =>
      rw [map_add, map_add, TensorProduct.tmul_add, map_add, hs, ht]
  have ha : a ⊗ₜ[R] u = a • ((1 : B₀ ⊗[R] H) ⊗ₜ[R] u) := by
    simp [TensorProduct.smul_tmul']
  rw [LinearMap.comp_apply, ha, map_smul, map_smul, map_smul, honetmul]

/-- Explicit left `(B₀ ⊗[R] H)`-linear canonical equivalence
`(((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)) ≃ₗ[B₀ ⊗[R] H]
(B₀ ⊗[R] H) ⊗[R] H` on the trivial bundle over a Hopf algebra. -/
noncomputable def trivialBundleBalancedCanonicalEquiv :
    let _ := trivialBundle R H B₀
    (((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)) ≃ₗ[B₀ ⊗[R] H]
      (B₀ ⊗[R] H) ⊗[R] H :=
  let _ := trivialBundle R H B₀
  LinearEquiv.ofLinearMap (balancedCanonicalMap R H (B₀ ⊗[R] H))
    (trivialBundleBalancedInverse R H B₀)
    (balancedCanonicalMap_comp_trivialBundleBalancedInverse R H B₀)
    (trivialBundleBalancedInverse_comp_balancedCanonicalMap R H B₀)

/-- Definitional unfolding of `trivialBundleBalancedCanonicalEquiv` via
`LinearEquiv.ofLinearMap`. -/
theorem trivialBundleBalancedCanonicalEquiv_def :
    (let _ := trivialBundle R H B₀; trivialBundleBalancedCanonicalEquiv R H B₀) =
      (let _ := trivialBundle R H B₀;
        LinearEquiv.ofLinearMap (balancedCanonicalMap R H (B₀ ⊗[R] H))
          (trivialBundleBalancedInverse R H B₀)
          (balancedCanonicalMap_comp_trivialBundleBalancedInverse R H B₀)
          (trivialBundleBalancedInverse_comp_balancedCanonicalMap R H B₀)) :=
  (rfl)

variable {R H B₀}

/-- Forward evaluation of `trivialBundleBalancedCanonicalEquiv R H B₀` agrees with
`balancedCanonicalMap R H (B₀ ⊗[R] H)`. -/
@[simp, grind =]
theorem trivialBundleBalancedCanonicalEquiv_apply
    (q : let _ := trivialBundle R H B₀;
      ((B₀ ⊗[R] H) ⊗[R] (B₀ ⊗[R] H)) ⧸ balancingSubmodule R H (B₀ ⊗[R] H)) :
    (let _ := trivialBundle R H B₀;
      trivialBundleBalancedCanonicalEquiv R H B₀ q) =
      (let _ := trivialBundle R H B₀; balancedCanonicalMap R H (B₀ ⊗[R] H) q) :=
  (rfl)

/-- Inverse evaluation of `trivialBundleBalancedCanonicalEquiv R H B₀` agrees with
`trivialBundleBalancedInverse R H B₀`. -/
@[simp, grind =]
theorem trivialBundleBalancedCanonicalEquiv_symm_apply
    (w : (B₀ ⊗[R] H) ⊗[R] H) :
    (let _ := trivialBundle R H B₀;
      (trivialBundleBalancedCanonicalEquiv R H B₀).symm w) =
      (let _ := trivialBundle R H B₀; trivialBundleBalancedInverse R H B₀ w) :=
  (rfl)

/-- Over any Hopf algebra `H` over a commutative ring `R` and any unital `R`-algebra `B₀` (with
zero flatness or bijective-antipode hypotheses), `trivialBundle R H B₀` is a balanced Hopf-Galois
extension of its coinvariants. -/
theorem isBalancedHopfGalois_trivialBundle :
    let _ := trivialBundle R H B₀
    IsBalancedHopfGalois R H (B₀ ⊗[R] H) := by
  dsimp only
  let _ := trivialBundle R H B₀
  rw [isBalancedHopfGalois_iff]
  exact (trivialBundleBalancedCanonicalEquiv R H B₀).bijective

/-- On `trivialBundle R H B₀`, the translation map sends `h : H` to the balanced quotient class of
`trivialConnectionMap R H B₀ h`. -/
@[simp]
theorem translationMap_trivialBundle_apply (h : H) :
    (let _ : ComoduleAlgebra R H (B₀ ⊗[R] H) := trivialBundle R H B₀;
      let _ : IsBalancedHopfGalois R H (B₀ ⊗[R] H) := isBalancedHopfGalois_trivialBundle;
      translationMap R H (B₀ ⊗[R] H) h) =
      (let _ : ComoduleAlgebra R H (B₀ ⊗[R] H) := trivialBundle R H B₀;
        Submodule.Quotient.mk (trivialConnectionMap R H B₀ h)) := by
  dsimp only
  let _ : ComoduleAlgebra R H (B₀ ⊗[R] H) := trivialBundle R H B₀
  let _ : IsBalancedHopfGalois R H (B₀ ⊗[R] H) := isBalancedHopfGalois_trivialBundle
  apply (balancedCanonicalEquiv R H (B₀ ⊗[R] H)).injective
  rw [balancedCanonicalEquiv_translationMap, balancedCanonicalEquiv_mk]
  exact (totalCanonicalMap_trivialConnectionMap (R := R) (H := H) (B₀ := B₀) h).symm

end TrivialConnectionRing

/-! ### Group-algebra Hopf properties and nontriviality witnesses -/

section GroupAlgebraSemiring

variable {R B₀ G : Type*} [CommSemiring R] [Semiring B₀] [Algebra R B₀] [Group G]

/-- Over any commutative semiring `R` and group `G`, the antipode of the group Hopf algebra
`MonoidAlgebra R G` is involutive. -/
@[simp, grind =]
theorem antipode_antipode_monoidAlgebra (x : MonoidAlgebra R G) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R x) = x := by
  have hcomp :
      (HopfAlgebra.antipode R : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) ∘ₗ
        HopfAlgebra.antipode R = LinearMap.id := by
    refine MonoidAlgebra.lhom_ext' fun g ↦ ?_
    ext r
    simp
  exact LinearMap.congr_fun hcomp x

/-- Linear-map involutivity `S ∘ₗ S = id` of the antipode on `MonoidAlgebra R G`. -/
@[simp]
theorem antipode_comp_antipode_monoidAlgebra :
    (HopfAlgebra.antipode R : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) ∘ₗ
      HopfAlgebra.antipode R = LinearMap.id :=
  LinearMap.ext antipode_antipode_monoidAlgebra

/-- The antipode of `MonoidAlgebra R G` is bijective for every group `G` and commutative semiring
`R`, without requiring `G` to be commutative. -/
theorem bijective_antipode_monoidAlgebra :
    Function.Bijective (HopfAlgebra.antipode R : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) :=
  Function.Involutive.bijective antipode_antipode_monoidAlgebra

/-- Over a nontrivial `R`-algebra `B₀`, the trivial group-algebra bundle
`B₀ ⊗[R] MonoidAlgebra R G` is nontrivial, witnessed via `counitRight` on `1 ⊗ₜ 1`. -/
theorem nontrivial_trivialBundle_monoidAlgebra [Nontrivial B₀] :
    Nontrivial (B₀ ⊗[R] MonoidAlgebra R G) := by
  refine ⟨⟨(1 : B₀) ⊗ₜ[R] (1 : MonoidAlgebra R G), 0, fun h ↦ ?_⟩⟩
  have hc := congrArg (counitRight R (MonoidAlgebra R G) B₀) h
  rw [counitRight_tmul_one, map_zero] at hc
  exact one_ne_zero hc

end GroupAlgebraSemiring

section GroupAlgebraAugmentationMem

variable {R G : Type*} [CommRing R] [Group G]

/-- For every `g : G`, the element `single g 1 - 1` lies in the augmentation submodule of
`MonoidAlgebra R G`. -/
theorem single_sub_one_mem_augmentationSubmodule (g : G) :
    MonoidAlgebra.single g (1 : R) - 1 ∈
      Comodule.augmentationSubmodule R (MonoidAlgebra R G) := by
  simp

end GroupAlgebraAugmentationMem

section GroupAlgebraAugmentationNontrivial

variable {R G : Type*} [CommRing R] [Nontrivial R] [Group G]

/-- Over a nontrivial commutative ring `R`, `single g 1 - 1` in `MonoidAlgebra R G` is nonzero for
every non-identity group element `g ≠ 1`. -/
theorem single_sub_one_ne_zero_of_ne_one {g : G} (hg : g ≠ 1) :
    (MonoidAlgebra.single g (1 : R) - 1 : MonoidAlgebra R G) ≠ 0 := by
  intro hzero
  have hc := congrArg (Comodule.monoidCoeff R G g) hzero
  rw [map_sub, map_zero, Comodule.monoidCoeff_apply, Comodule.monoidCoeff_apply] at hc
  have h1 : (MonoidAlgebra.single g (1 : R)).coeff g = 1 := by simp
  have h2 : (1 : MonoidAlgebra R G).coeff g = 0 := by
    rw [MonoidAlgebra.one_def]
    simp [hg.symm]
  rw [h1, h2, sub_zero] at hc
  exact one_ne_zero hc

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, the augmentation submodule
`Comodule.augmentationSubmodule R (MonoidAlgebra R G)` is nontrivial. -/
theorem nontrivial_augmentationSubmodule_monoidAlgebra [Nontrivial G] :
    Nontrivial (Comodule.augmentationSubmodule R (MonoidAlgebra R G)) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine ⟨⟨⟨MonoidAlgebra.single g (1 : R) - 1, single_sub_one_mem_augmentationSubmodule g⟩,
    0, ?_⟩⟩
  intro h
  exact single_sub_one_ne_zero_of_ne_one hg (congrArg Subtype.val h)

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, the augmentation submodule
`Comodule.augmentationSubmodule R (MonoidAlgebra R G)` is nonzero (`≠ ⊥`). -/
theorem augmentationSubmodule_monoidAlgebra_ne_bot [Nontrivial G] :
    Comodule.augmentationSubmodule R (MonoidAlgebra R G) ≠ ⊥ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro hbot
  have hmem := single_sub_one_mem_augmentationSubmodule (R := R) g
  rw [hbot, Submodule.mem_bot] at hmem
  exact single_sub_one_ne_zero_of_ne_one hg hmem

end GroupAlgebraAugmentationNontrivial

/-! ### Trivial comodule algebra and non-principal group-algebra witnesses -/

section TrivialComoduleAlgebra

variable {R C A : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [Semiring A] [Algebra R A]

private theorem trivial_coact_apply_aux (a : A) :
    (let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A;
      Comodule.coact (R := R) (C := C) a) = a ⊗ₜ[R] (1 : C) := by
  let inst : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A
  have h : inst.toComodule = Comodule.trivial (R := R) (C := C) (M := A) :=
    toComodule_trivial R C A
  change inst.toComodule.coact a = a ⊗ₜ[R] (1 : C)
  rw [h]
  exact Comodule.trivial_coact_apply a

/-- Under `ComoduleAlgebra.trivial R C A`, every element of `A` is coinvariant. -/
theorem mem_coinvariants_trivial (a : A) :
    (let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A;
      a ∈ coinvariants R C A) := by
  dsimp only
  let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A
  rw [mem_coinvariants]
  exact trivial_coact_apply_aux a

/-- Under `ComoduleAlgebra.trivial R C A`, the coinvariant subalgebra is `⊤`. -/
@[simp]
theorem coinvariants_trivial_eq_top :
    (let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A;
      coinvariants R C A) = ⊤ := by
  dsimp only
  let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A
  exact eq_top_iff.mpr fun a _ ↦ mem_coinvariants_trivial a

/-- Under `ComoduleAlgebra.trivial R C A`, `totalCanonicalMap` sends `x ⊗ₜ[R] y` to
`(x * y) ⊗ₜ[R] 1`. -/
@[simp high, grind =]
theorem totalCanonicalMap_trivial_tmul (x y : A) :
    (let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A;
      totalCanonicalMap R C A (x ⊗ₜ[R] y)) = (x * y) ⊗ₜ[R] (1 : C) := by
  dsimp only
  let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A
  rw [totalCanonicalMap_tmul, trivial_coact_apply_aux, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul]

/-- Under `ComoduleAlgebra.trivial R C A`, `totalCanonicalMap` sends every `z : A ⊗[R] A` to
`(LinearMap.mul' R A z) ⊗ₜ[R] 1`. -/
theorem totalCanonicalMap_trivial_eq_mul_tmul_one (z : A ⊗[R] A) :
    (let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A;
      totalCanonicalMap R C A z) = (LinearMap.mul' R A z) ⊗ₜ[R] (1 : C) := by
  dsimp only
  let _ : ComoduleAlgebra R C A := ComoduleAlgebra.trivial R C A
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [LinearMap.mul'_apply]
    exact totalCanonicalMap_trivial_tmul x y
  | add s t hs ht =>
    rw [map_add, map_add, TensorProduct.add_tmul, hs, ht]

end TrivialComoduleAlgebra

section TrivialNegativeWitness

variable {R G : Type*} [CommRing R] [Nontrivial R] [Group G]

/-- Over a nontrivial commutative ring `R`, equipping `R` with the trivial right
`MonoidAlgebra R G`-coaction leaves `1 ⊗ₜ[R] single g 1` outside the range of `totalCanonicalMap`
for every `g ≠ 1`. -/
theorem one_tmul_single_notMem_range_totalCanonicalMap_trivial {g : G} (hg : g ≠ 1) :
    let _ : ComoduleAlgebra R (MonoidAlgebra R G) R :=
      ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
    (1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R) ∉
      LinearMap.range (totalCanonicalMap R (MonoidAlgebra R G) R) := by
  dsimp only
  let _ : ComoduleAlgebra R (MonoidAlgebra R G) R :=
    ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
  rintro ⟨z, hz⟩
  let φ : R ⊗[R] MonoidAlgebra R G →ₗ[R] R :=
    Comodule.monoidCoeff R G g ∘ₗ (TensorProduct.lid R (MonoidAlgebra R G)).toLinearMap
  have hφ := congrArg φ hz
  have hz' : totalCanonicalMap R (MonoidAlgebra R G) R z =
      (LinearMap.mul' R R z) ⊗ₜ[R] (1 : MonoidAlgebra R G) :=
    totalCanonicalMap_trivial_eq_mul_tmul_one z
  rw [hz'] at hφ
  have hlhs : φ ((LinearMap.mul' R R z) ⊗ₜ[R] (1 : MonoidAlgebra R G)) = 0 := by
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      map_smul, Comodule.monoidCoeff_apply]
    have h1 : (1 : MonoidAlgebra R G).coeff g = 0 := by
      rw [MonoidAlgebra.one_def]
      simp [hg.symm]
    rw [h1, smul_zero]
  have hrhs : φ ((1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)) = 1 := by
    simp [φ]
  rw [hlhs, hrhs] at hφ
  exact zero_ne_one hφ

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, `R` equipped with the
trivial `MonoidAlgebra R G`-coaction fails `HasSurjectiveCanonicalMap`. -/
theorem not_hasSurjectiveCanonicalMap_trivial_monoidAlgebra [Nontrivial G] :
    let _ : ComoduleAlgebra R (MonoidAlgebra R G) R :=
      ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
    ¬ HasSurjectiveCanonicalMap R (MonoidAlgebra R G) R := by
  dsimp only
  let _ : ComoduleAlgebra R (MonoidAlgebra R G) R :=
    ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
  rw [hasSurjectiveCanonicalMap_iff]
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro hsurj
  exact one_tmul_single_notMem_range_totalCanonicalMap_trivial hg
    (hsurj ((1 : R) ⊗ₜ[R] MonoidAlgebra.single g (1 : R)))

/-- Over a nontrivial commutative ring `R` and a nontrivial group `G`, `R` equipped with the
trivial `MonoidAlgebra R G`-coaction fails `IsBalancedHopfGalois`. -/
theorem not_isBalancedHopfGalois_trivial_monoidAlgebra [Nontrivial G] :
    let _ : ComoduleAlgebra R (MonoidAlgebra R G) R :=
      ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
    ¬ IsBalancedHopfGalois R (MonoidAlgebra R G) R := by
  dsimp only
  let _ : ComoduleAlgebra R (MonoidAlgebra R G) R :=
    ComoduleAlgebra.trivial R (MonoidAlgebra R G) R
  intro hbal
  exact not_hasSurjectiveCanonicalMap_trivial_monoidAlgebra (R := R) (G := G)
    hbal.toHasSurjectiveCanonicalMap

end TrivialNegativeWitness

end TauCeti.ComoduleAlgebra
