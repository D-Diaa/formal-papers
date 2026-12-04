module

public import PaperLib.Algebra.HopfAlgebra.BicrossedProduct

/-!
# Universal Property, Exact Factorization, and Noncommutative Examples of Bicrossed Products

This module develops the universal mapping property of Takeuchi–Majid bicrossed products
`Bialgebra.BicrossedProduct mp` ($A \bowtie H$), the canonical bialgebra isomorphism
$A \bowtie_{\mathrm{triv}} H \simeq_{\mathrm{bi}} A \otimes_R H$ for trivial actions, and an
explicit noncommutative group-algebra bicrossed product $R[C_3] \bowtie R[C_2]$:

1. **Universal property (`IsBicrossedPair`, `lift`, `bialgLift`, `algHom_ext`, `bialgHom_ext`)**:
   compatible pairs of $R$-algebra or $R$-bialgebra morphisms $f : A \to B$ and $g : H \to B$
   satisfying $g(u)f(a) = \sum f(u_{(1)} \triangleright a_{(1)}) g(u_{(2)} \triangleleft a_{(2)})$
   extend uniquely to $A \bowtie H$.
2. **Trivial-action bialgebra equivalence (`trivialBialgEquiv`)**: when
   `mp = MatchedPair.trivial R A H`, the bicrossed product $A \bowtie H$ is canonically
   isomorphic as an $R$-bialgebra to `A ⊗[R] H`.
3. **Noncommutative group-algebra witness (`c2C3Act`, `matchedPairC2C3`,
   `exists_nontrivial_noncomm_bicrossedProduct`)**: sign-inversion action of
   `Multiplicative (ZMod 2)` on `Multiplicative (ZMod 3)` produces a noncommutative bicrossed
   product over any nontrivial commutative semiring $R$.

## Main declarations

- `Bialgebra.BicrossedProduct.crossEval`, `Bialgebra.BicrossedProduct.IsBicrossedPair`.
- `Bialgebra.BicrossedProduct.lift`, `Bialgebra.BicrossedProduct.algHom_ext`.
- `Bialgebra.BicrossedProduct.bialgLift`, `Bialgebra.BicrossedProduct.bialgHom_ext`.
- `Bialgebra.BicrossedProduct.trivialBialgEquiv`,
  `Bialgebra.BicrossedProduct.trivialBialgEquiv_bowtie`.
- `Bialgebra.BicrossedProduct.c2C3Act`, `Bialgebra.BicrossedProduct.matchedPairC2C3`,
  `Bialgebra.BicrossedProduct.exists_nontrivial_noncomm_bicrossedProduct`.
-/

@[expose] public section

open scoped Coalgebra TensorProduct

namespace Bialgebra

namespace BicrossedProduct

universe u v w uB

local notation "ℛ" => Coalgebra.repr

section UniversalProperty

variable {R : Type u} {A : Type v} {H : Type w} {B : Type uB}
  [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H]
  [Semiring B] [Algebra R B]

/-- Evaluation of the cross-commutation sum
`∑ f (u_{(1)} ▷ a_{(1)}) * g (u_{(2)} ◁ a_{(2)})` in `B` via `Coalgebra.comul (u ⊗ₜ[R] a)`. -/
noncomputable def crossEval (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B)
    (u : H) (a : A) : B :=
  LinearMap.mul' R B
    (_root_.TensorProduct.map
      (f.toLinearMap ∘ₗ _root_.TensorProduct.lift mp.leftAct)
      (g.toLinearMap ∘ₗ _root_.TensorProduct.lift mp.rightAct)
      (Coalgebra.comul (R := R) (u ⊗ₜ[R] a)))

/-- `crossEval` expressed in terms of explicit coalgebra representations `ru` and `ra`. -/
theorem crossEval_eq_sum (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B)
    {u : H} {a : A} {ι κ : Type*} (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    crossEval mp f g u a =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        f (mp.leftAct (ru.left i) (ra.left j)) * g (mp.rightAct (ru.right i) (ra.right j)) := by
  unfold crossEval
  rw [← (ru.tmul ra).eq, map_sum, map_sum]
  simp [Finset.sum_product]

/-- Compatibility predicate for a pair of $R$-algebra homomorphisms `f : A →ₐ[R] B` and
`g : H →ₐ[R] B` to induce a homomorphism `A ⋈ H →ₐ[R] B`:
`g u * f a = ∑ f (u_{(1)} ▷ a_{(1)}) * g (u_{(2)} ◁ a_{(2)})`. -/
def IsBicrossedPair (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B) : Prop :=
  ∀ (u : H) (a : A), g u * f a = crossEval mp f g u a

/-- Universal $R$-algebra homomorphism `A ⋈ H →ₐ[R] B` induced by a compatible pair
`(f, g)` (`IsBicrossedPair mp f g`), sending `a ⋈ u ↦ f a * g u`. -/
noncomputable def lift (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B)
    (h : IsBicrossedPair mp f g) : BicrossedProduct mp →ₐ[R] B :=
  let L : BicrossedProduct mp →ₗ[R] B :=
    (_root_.TensorProduct.lift <| LinearMap.mk₂ R
      (fun a u ↦ f a * g u)
      (fun _ _ _ ↦ by rw [map_add, add_mul])
      (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc])
      (fun _ _ _ ↦ by rw [map_add, mul_add])
      (fun _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm])) ∘ₗ
      (toTensorLinearEquiv mp).toLinearMap
  have hL : ∀ (a : A) (u : H), L (bowtie a u) = f a * g u := fun _ _ ↦ rfl
  { toFun := L
    map_zero' := map_zero L
    map_add' := map_add L
    map_one' := by
      change L (bowtie 1 1) = 1
      simp [hL]
    map_mul' x y := by
      change L (x * y) = L x * L y
      induction x using inductionOn with
      | hbowtie a u =>
        induction y using inductionOn with
        | hbowtie b v =>
          rw [bowtie_mul_bowtie a b (ℛ R u) (ℛ R b) v, map_sum]
          have hinner : ∀ i ∈ (ℛ R u).index,
              L (∑ j ∈ (ℛ R b).index,
                bowtie (a * mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j))
                  (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j) * v)) =
              ∑ j ∈ (ℛ R b).index,
                (f a * f (mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j))) *
                  (g (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j)) * g v) := fun i _ ↦ by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hL, map_mul, map_mul]
          rw [Finset.sum_congr rfl hinner, hL]
          have hcomm : g u * f b =
              ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R b).index,
                f (mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j)) *
                  g (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j)) :=
            (h u b).trans (crossEval_eq_sum mp f g (ℛ R u) (ℛ R b))
          calc
            ∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R b).index,
                  (f a * f (mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j))) *
                    (g (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j)) * g v)
                = f a * ((∑ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R b).index,
                    f (mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j)) *
                      g (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j))) * g v) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            _ = f a * ((g u * f b) * g v) := by rw [← hcomm]
            _ = (f a * g u) * (f b * g v) := by simp only [mul_assoc]
        | hadd y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, map_add, mul_add, hy₁, hy₂]
      | hadd x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, map_add, add_mul, hx₁, hx₂]
    commutes' r := by
      change L (r • bowtie 1 1) = algebraMap R B r
      rw [map_smul, hL, map_one f, map_one g, mul_one, Algebra.algebraMap_eq_smul_one] }

@[simp, grind =]
theorem lift_bowtie (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B)
    (h : IsBicrossedPair mp f g) (a : A) (u : H) :
    lift mp f g h (bowtie a u) = f a * g u :=
  rfl

@[simp]
theorem lift_comp_includeLeft (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B)
    (h : IsBicrossedPair mp f g) :
    (lift mp f g h).comp (includeLeft mp).toAlgHom = f :=
  AlgHom.ext fun a ↦ by simp

@[simp]
theorem lift_comp_includeRight (mp : MatchedPair R A H) (f : A →ₐ[R] B) (g : H →ₐ[R] B)
    (h : IsBicrossedPair mp f g) :
    (lift mp f g h).comp (includeRight mp).toAlgHom = g :=
  AlgHom.ext fun u ↦ by simp

/-- Uniqueness of $R$-algebra homomorphisms out of `BicrossedProduct mp`: two morphisms agreeing
on `includeLeft mp` and `includeRight mp` are equal. -/
theorem algHom_ext {mp : MatchedPair R A H} {φ ψ : BicrossedProduct mp →ₐ[R] B}
    (hL : φ.comp (includeLeft mp).toAlgHom = ψ.comp (includeLeft mp).toAlgHom)
    (hR : φ.comp (includeRight mp).toAlgHom = ψ.comp (includeRight mp).toAlgHom) :
    φ = ψ :=
  AlgHom.ext fun z ↦ by
    induction z using inductionOn with
    | hbowtie a u =>
      rw [← includeLeft_mul_includeRight, map_mul, map_mul]
      exact congrArg₂ (· * ·) (AlgHom.congr_fun hL a) (AlgHom.congr_fun hR u)
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]

end UniversalProperty

section BialgUniversal

variable {R : Type u} {A : Type v} {H : Type w} {B : Type uB}
  [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H]
  [Semiring B] [Bialgebra R B]

/-- Universal $R$-bialgebra homomorphism `A ⋈ H →ₐc[R] B` induced by a compatible pair of
$R$-bialgebra homomorphisms `(f, g)`. -/
noncomputable def bialgLift (mp : MatchedPair R A H) (f : A →ₐc[R] B) (g : H →ₐc[R] B)
    (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) : BicrossedProduct mp →ₐc[R] B where
  toFun := lift mp f.toAlgHom g.toAlgHom h
  map_one' := map_one _
  map_mul' := map_mul _
  map_add' := map_add _
  map_smul' r x := by simp only [RingHom.id_apply, map_smul]
  counit_comp := linearMap_ext fun a u ↦ by
    change Coalgebra.counit (R := R) (lift mp f.toAlgHom g.toAlgHom h (bowtie a u)) =
      Coalgebra.counit (R := R) (bowtie (mp := mp) a u)
    rw [lift_bowtie, Bialgebra.counit_mul, counit_bowtie]
    exact congrArg₂ (· * ·) (LinearMap.congr_fun f.counit_comp a)
      (LinearMap.congr_fun g.counit_comp u)
  map_comp_comul := linearMap_ext fun a u ↦ by
    symm
    change Coalgebra.comul (R := R) (lift mp f.toAlgHom g.toAlgHom h (bowtie a u)) =
      _root_.TensorProduct.map (lift mp f.toAlgHom g.toAlgHom h).toLinearMap
        (lift mp f.toAlgHom g.toAlgHom h).toLinearMap
        (Coalgebra.comul (R := R) (bowtie (mp := mp) a u))
    rw [lift_bowtie, BialgHom.coe_toAlgHom, BialgHom.coe_toAlgHom,
      Bialgebra.comul_mul, comul_bowtie_eq_sum (ℛ R a) (ℛ R u), map_sum]
    have hf : Coalgebra.comul (R := R) (f a) =
        ∑ i ∈ (ℛ R a).index, f ((ℛ R a).left i) ⊗ₜ[R] f ((ℛ R a).right i) := by
      have hc := LinearMap.congr_fun f.map_comp_comul a
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ R a).eq, map_sum] at hc
      simpa [BialgHom.toCoalgHom_apply] using hc.symm
    have hg : Coalgebra.comul (R := R) (g u) =
        ∑ j ∈ (ℛ R u).index, g ((ℛ R u).left j) ⊗ₜ[R] g ((ℛ R u).right j) := by
      have hc := LinearMap.congr_fun g.map_comp_comul u
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ R u).eq, map_sum] at hc
      simpa [BialgHom.toCoalgHom_apply] using hc.symm
    rw [hf, hg, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [lift_bowtie]

@[simp, grind =]
theorem bialgLift_apply (mp : MatchedPair R A H) (f : A →ₐc[R] B) (g : H →ₐc[R] B)
    (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) (x : BicrossedProduct mp) :
    bialgLift mp f g h x = lift mp f.toAlgHom g.toAlgHom h x :=
  rfl

@[simp]
theorem bialgLift_comp_includeLeft (mp : MatchedPair R A H) (f : A →ₐc[R] B) (g : H →ₐc[R] B)
    (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) :
    (bialgLift mp f g h).comp (includeLeft mp) = f :=
  BialgHom.coe_toAlgHom_injective (lift_comp_includeLeft mp f.toAlgHom g.toAlgHom h)

@[simp]
theorem bialgLift_comp_includeRight (mp : MatchedPair R A H) (f : A →ₐc[R] B) (g : H →ₐc[R] B)
    (h : IsBicrossedPair mp f.toAlgHom g.toAlgHom) :
    (bialgLift mp f g h).comp (includeRight mp) = g :=
  BialgHom.coe_toAlgHom_injective (lift_comp_includeRight mp f.toAlgHom g.toAlgHom h)

/-- Uniqueness of $R$-bialgebra homomorphisms out of `BicrossedProduct mp`. -/
theorem bialgHom_ext {mp : MatchedPair R A H} {φ ψ : BicrossedProduct mp →ₐc[R] B}
    (hL : φ.comp (includeLeft mp) = ψ.comp (includeLeft mp))
    (hR : φ.comp (includeRight mp) = ψ.comp (includeRight mp)) :
    φ = ψ :=
  BialgHom.coe_toAlgHom_injective <| algHom_ext
    (congrArg BialgHom.toAlgHom hL) (congrArg BialgHom.toAlgHom hR)

end BialgUniversal

section TrivialEquiv

/-- The canonical bialgebra inclusions `A →ₐc[R] A ⊗[R] H` and `H →ₐc[R] A ⊗[R] H` form a
compatible bicrossed pair for `MatchedPair.trivial R A H`. -/
theorem isBicrossedPair_trivial (R : Type u) (A : Type v) (H : Type w)
    [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H] :
    IsBicrossedPair (MatchedPair.trivial R A H)
      (TauCeti.Bialgebra.TensorProduct.includeLeft : A →ₐc[R] A ⊗[R] H).toAlgHom
      (TauCeti.Bialgebra.TensorProduct.includeRight : H →ₐc[R] A ⊗[R] H).toAlgHom := by
  intro u a
  rw [crossEval_eq_sum _ _ _ (ℛ R u) (ℛ R a)]
  simp only [BialgHom.coe_toAlgHom, TauCeti.Bialgebra.TensorProduct.includeLeft_apply,
    TauCeti.Bialgebra.TensorProduct.includeRight_apply, MatchedPair.trivial_leftAct,
    MatchedPair.trivial_rightAct, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h1 : ∀ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R a).index,
      (Coalgebra.counit (R := R) ((ℛ R u).left i) • (ℛ R a).left j) ⊗ₜ[R]
        (Coalgebra.counit (R := R) ((ℛ R a).right j) • (ℛ R u).right i) =
      Coalgebra.counit (R := R) ((ℛ R u).left i) • (a ⊗ₜ[R] (ℛ R u).right i) := fun i _ ↦ by
    have ha : ∑ j ∈ (ℛ R a).index,
        Coalgebra.counit (R := R) ((ℛ R a).right j) • (ℛ R a).left j = a := by
      simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
        congrArg (_root_.TensorProduct.rid R A) (Coalgebra.sum_tmul_counit_eq (R := R) (ℛ R a))
    conv_rhs => rw [← ha, _root_.TensorProduct.sum_tmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.TensorProduct.tmul_smul, ← _root_.TensorProduct.smul_tmul',
      ← _root_.TensorProduct.smul_tmul', smul_smul, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl h1]
  have hu : ∑ i ∈ (ℛ R u).index,
      Coalgebra.counit (R := R) ((ℛ R u).left i) • (a ⊗ₜ[R] (ℛ R u).right i) =
      a ⊗ₜ[R] u := by
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R u), _root_.TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.tmul_smul]
  exact hu.symm

/-- Canonical $R$-bialgebra isomorphism
`BicrossedProduct (MatchedPair.trivial R A H) ≃ₐc[R] A ⊗[R] H`
identifying the bicrossed product with trivial actions with the tensor product bialgebra. -/
noncomputable def trivialBialgEquiv (R : Type u) (A : Type v) (H : Type w)
    [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H] :
    BicrossedProduct (MatchedPair.trivial R A H) ≃ₐc[R] A ⊗[R] H :=
  let φ : BicrossedProduct (MatchedPair.trivial R A H) →ₐc[R] A ⊗[R] H :=
    bialgLift (MatchedPair.trivial R A H)
      TauCeti.Bialgebra.TensorProduct.includeLeft
      TauCeti.Bialgebra.TensorProduct.includeRight
      (isBicrossedPair_trivial R A H)
  BialgEquiv.ofBijective φ
    (by
      have heq : φ.toLinearMap =
          (toTensorLinearEquiv (MatchedPair.trivial R A H)).toLinearMap :=
        linearMap_ext fun a u ↦ by
          change φ (bowtie a u) = a ⊗ₜ[R] u
          simp [φ]
      have hfun : (φ : BicrossedProduct (MatchedPair.trivial R A H) → A ⊗[R] H) =
          toTensorLinearEquiv (MatchedPair.trivial R A H) :=
        funext fun x ↦ DFunLike.congr_fun heq x
      rw [hfun]
      exact (toTensorLinearEquiv (MatchedPair.trivial R A H)).bijective)

@[simp, grind =]
theorem trivialBialgEquiv_bowtie (R : Type u) (A : Type v) (H : Type w)
    [CommSemiring R] [Semiring A] [Bialgebra R A] [Semiring H] [Bialgebra R H]
    (a : A) (u : H) :
    trivialBialgEquiv R A H (bowtie a u) = a ⊗ₜ[R] u := by
  change bialgLift (MatchedPair.trivial R A H)
    TauCeti.Bialgebra.TensorProduct.includeLeft
    TauCeti.Bialgebra.TensorProduct.includeRight
    (isBicrossedPair_trivial R A H) (bowtie a u) = a ⊗ₜ[R] u
  simp

end TrivialEquiv

section NoncommutativeWitness

/-- Monoid action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod 3)` by inversion:
`1` acts as the identity and the generator acts by `x ↦ x⁻¹` (sending `1 ↦ 2` in `ZMod 3`). -/
def c2C3Act : Multiplicative (ZMod 2) →* Monoid.End (Multiplicative (ZMod 3)) where
  toFun ε :=
    { toFun := fun x ↦ if ε.toAdd = 0 then x else x⁻¹
      map_one' := by split_ifs <;> simp
      map_mul' := fun x y ↦ by split_ifs <;> simp [mul_inv_rev, mul_comm] }
  map_one' := MonoidHom.ext fun x ↦ by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then x else x⁻¹) = x
    simp
  map_mul' ε₁ ε₂ := MonoidHom.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective ε₁
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective ε₂
    change (if (Multiplicative.ofAdd a * Multiplicative.ofAdd b).toAdd = 0 then x else x⁻¹) =
      (if a = 0 then (if b = 0 then x else x⁻¹) else (if b = 0 then x else x⁻¹)⁻¹)
    simp only [toAdd_mul, toAdd_ofAdd]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb; simp
    · subst ha; simp [hb]
    · subst hb; simp [ha]
    · have ha1 : a = 1 := by revert a ha; decide
      have hb1 : b = 1 := by revert b hb; decide
      subst ha1 hb1
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      have h1 : (1 : ZMod 2) ≠ 0 := by decide
      simp [h11, h1]

/-- Matched pair of group $R$-bialgebras `MonoidAlgebra R (Multiplicative (ZMod 3))` and
`MonoidAlgebra R (Multiplicative (ZMod 2))` induced by `c2C3Act`. -/
noncomputable def matchedPairC2C3 (R : Type u) [CommSemiring R] :
    MatchedPair R (MonoidAlgebra R (Multiplicative (ZMod 3)))
      (MonoidAlgebra R (Multiplicative (ZMod 2))) :=
  MatchedPair.ofMonoidHomAction c2C3Act

/-- For every nontrivial commutative semiring `R`, the bicrossed product
`BicrossedProduct (matchedPairC2C3 R)` is a noncommutative $R$-bialgebra
(`R[C₃] ⋈ R[C₂] ≅ R[S₃]`). -/
theorem exists_nontrivial_noncomm_bicrossedProduct (R : Type u) [CommSemiring R] [Nontrivial R] :
    ∃ x y : BicrossedProduct (matchedPairC2C3 R), x * y ≠ y * x := by
  let σ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  let τ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let x : BicrossedProduct (matchedPairC2C3 R) := bowtie (MonoidAlgebra.single σ (1 : R)) 1
  let y : BicrossedProduct (matchedPairC2C3 R) := bowtie 1 (MonoidAlgebra.single τ (1 : R))
  refine ⟨x, y, fun h ↦ ?_⟩
  have hxy : x * y = bowtie (MonoidAlgebra.single σ (1 : R)) (MonoidAlgebra.single τ (1 : R)) := by
    simp [x, y, bowtie_mul_one_bowtie]
  have hyx : y * x =
      bowtie (MonoidAlgebra.single (Multiplicative.ofAdd (2 : ZMod 3)) (1 : R))
        (MonoidAlgebra.single τ (1 : R)) := by
    let rτ : Coalgebra.Repr R (MonoidAlgebra.single τ (1 : R)) Unit :=
      ⟨{()}, fun _ ↦ MonoidAlgebra.single τ 1, fun _ ↦ MonoidAlgebra.single τ 1, by simp⟩
    let rσ : Coalgebra.Repr R (MonoidAlgebra.single σ (1 : R)) Unit :=
      ⟨{()}, fun _ ↦ MonoidAlgebra.single σ 1, fun _ ↦ MonoidAlgebra.single σ 1, by simp⟩
    simp only [y, x]
    rw [bowtie_mul_bowtie _ _ rτ rσ (1 : MonoidAlgebra R (Multiplicative (ZMod 2)))]
    have hact : c2C3Act τ σ = Multiplicative.ofAdd (2 : ZMod 3) := by
      change (if (1 : ZMod 2) = 0 then σ else σ⁻¹) = Multiplicative.ofAdd (2 : ZMod 3)
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      change Multiplicative.ofAdd (-(1 : ZMod 3)) = Multiplicative.ofAdd (2 : ZMod 3)
      congr 1
    dsimp only [rτ, rσ]
    rw [Finset.sum_singleton, Finset.sum_singleton]
    simp only [matchedPairC2C3,
      MatchedPair.ofMonoidHomAction_leftAct_single, MatchedPair.ofMonoidHomAction_rightAct,
      MonoidAlgebra.counit_single, CommSemiring.counit_apply, mul_one, one_smul, one_mul, hact]
  rw [hxy, hyx] at h
  have hproj := congrArg (counitRetractLeft (matchedPairC2C3 R)) h
  simp only [counitRetractLeft_bowtie, MonoidAlgebra.counit_single, CommSemiring.counit_apply,
    one_smul] at hproj
  have heq : σ = Multiplicative.ofAdd (2 : ZMod 3) :=
    MonoidAlgebra.single_left_injective (one_ne_zero : (1 : R) ≠ 0) hproj
  have h12 : (1 : ZMod 3) = 2 := congrArg Multiplicative.toAdd heq
  exact absurd h12 (by decide)

end NoncommutativeWitness

end BicrossedProduct

end Bialgebra
