module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CanonicalBaseChange
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainSlopeSpec
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LaurentSubstUnique

/-!
# Function-Field Structure and Genus of the Algebraic-Closure Base Change

This file develops the algebraic-closure base change `Ω ⊗[L] F₁` of the elliptic-chain function
field `F₁ = chainField 1 g` over `L = K⸨T⸩`, where `Ω = AlgebraicClosure (LaurentSeries K)`.

## Main results

* `AlgebraicGeometry.tensorMap_injective_of_injective`: base change of an injective `L`-algebra
  homomorphism along `⊗[L] C` stays injective over a field `L`.
* `AlgebraicGeometry.lift_tensor_injective_and_disjoint`: linear disjointness tower property
  lifting any finite embedding `ψ : M →+* L` (extending `laurentSubst he u₀`) to an injective,
  linearly disjoint ring homomorphism `Φ : M ⊗[L] F₁ →+* twistedChainField e u₀ g`.
* `AlgebraicGeometry.tensor_algClosed_isField`: `Ω ⊗[L] F₁` is a field whenever every finite
  subextension `M / L` embeds `M ⊗[L] F₁` into a domain.
* `AlgebraicGeometry.tensor_includeRight_linearDisjoint`: `a ↦ (1 : Ω) ⊗ₜ[L] a` preserves
  linear independence from `L` to `Ω`.
* `AlgebraicGeometry.tensor_functionField_and_deg_poles`: `Ω ⊗[L] F₁` is a function field over
  `Ω` with the same pole degree for `1 ⊗ₜ x₁` as for `x₁`.
* `AlgebraicGeometry.genus_tensor_eq_of_finite_descent`: `genus Ω (Ω ⊗[L] F₁) = g`.
-/

@[expose] public section

universe u

open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct IntermediateField

namespace AlgebraicGeometry

section ChainClosureField

/-- Helper constructing a ring homomorphism `M ⊗[L] F₁ →+* R` from commuting ring homomorphisms
agreeing on `L`, without introducing a local `Algebra L R` instance diamond. -/
private noncomputable def tensorRingHom {L M F₁ R : Type*} [CommRing L] [CommRing M] [Algebra L M]
    [CommRing F₁] [Algebra L F₁] [CommRing R] (φ : L →+* R) (f : M →+* R) (g : F₁ →+* R)
    (hf : ∀ c : L, f (algebraMap L M c) = φ c) (hg : ∀ c : L, g (algebraMap L F₁ c) = φ c) :
    M ⊗[L] F₁ →+* R :=
  let _ : Algebra L R := φ.toAlgebra
  (Algebra.TensorProduct.lift
    { f with commutes' := hf }
    { g with commutes' := hg }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

private theorem tensorRingHom_tmul {L M F₁ R : Type*} [CommRing L] [CommRing M] [Algebra L M]
    [CommRing F₁] [Algebra L F₁] [CommRing R] (φ : L →+* R) (f : M →+* R) (g : F₁ →+* R)
    (hf : ∀ c : L, f (algebraMap L M c) = φ c) (hg : ∀ c : L, g (algebraMap L F₁ c) = φ c)
    (m : M) (a : F₁) :
    tensorRingHom φ f g hf hg (m ⊗ₜ[L] a) = f m * g a := by
  let _ : Algebra L R := φ.toAlgebra
  exact Algebra.TensorProduct.lift_tmul
    ({ f with commutes' := hf } : M →ₐ[L] R)
    ({ g with commutes' := hg } : F₁ →ₐ[L] R)
    (fun _ _ ↦ Commute.all _ _) m a

/-- Tensoring an injective `L`-algebra map over a field `L` preserves injectivity. -/
theorem tensorMap_injective_of_injective {L A B C : Type*} [Field L]
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    (f : A →ₐ[L] B) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id L C)) := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Function.HasLeftInverse.injective ⟨TensorProduct.map g LinearMap.id, fun x ↦ by
    change (TensorProduct.map g LinearMap.id ∘ₗ TensorProduct.map f.toLinearMap LinearMap.id) x = x
    rw [← TensorProduct.map_comp, hg, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]⟩

/-- Scalar equivariance of `Algebra.TensorProduct.map M.val (AlgHom.id L F₁)`. -/
theorem tensorMap_smul {L Ω F₁ : Type*} [Field L] [Field Ω] [Algebra L Ω]
    [CommRing F₁] [Algebra L F₁] (M : IntermediateField L Ω) (m : M) (t : M ⊗[L] F₁) :
    Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (m • t) =
      (m : Ω) • Algebra.TensorProduct.map M.val (AlgHom.id L F₁) t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change (M.val (m * a)) ⊗ₜ[L] b = ((m : Ω) * M.val a) ⊗ₜ[L] b
    rw [map_mul]; rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Linear disjointness tower property: if `F₁` and `L'` are linearly disjoint over `L` (via
`laurentSubst`), and `M` embeds into `L'` extending `laurentSubst`, then `M ⊗[L] F₁` embeds
injectively and linearly disjointly over `M` into `F'`. -/
theorem lift_tensor_injective_and_disjoint {K E : Type u} [Field K] [IsAlgClosed K]
    [Field E] [Algebra K E] {hE : IsFunctionField K E} {O p q : Place K E} {up uq : E}
    (hup : p.ord up = 1) (huq : q.ord uq = 1) (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {g : ℕ} [NeZero g] {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {M : Type u} [Field M] [Algebra (LaurentSeries K) M] [FiniteDimensional (LaurentSeries K) M]
    (ψ : M →+* LaurentSeries K)
    (hψ_L : ∀ c : LaurentSeries K, ψ (algebraMap (LaurentSeries K) M c) = laurentSubst he u₀ c) :
    let F₁ := chainField hE O hup huq le_rfl g
    let F' := twistedChainField hE O hup huq he u₀ g
    ∃ Φ : M ⊗[LaurentSeries K] F₁ →+* F',
      (∀ m : M, Φ (m ⊗ₜ[LaurentSeries K] (1 : F₁)) = algebraMap (LaurentSeries K) F' (ψ m)) ∧
      (∀ a : F₁, Φ ((1 : M) ⊗ₜ[LaurentSeries K] a) = chainFieldBaseChange hE O hup huq he u₀ a) ∧
      Function.Injective Φ ∧
      (∀ {k : ℕ} {v : Fin k → M ⊗[LaurentSeries K] F₁},
        LinearIndependent M v → LinearIndependent (LaurentSeries K) (fun r ↦ Φ (v r))) := by
  classical
  intro F₁ F'
  let L := LaurentSeries K
  let Φ : M ⊗[L] F₁ →+* F' :=
    tensorRingHom
      ((algebraMap L F').comp (laurentSubst he u₀))
      ((algebraMap L F').comp ψ)
      (chainFieldBaseChange hE O hup huq he u₀ (g := g))
      (fun c ↦ congrArg (algebraMap L F') (hψ_L c))
      (fun c ↦ chainFieldBaseChange_scalar hE O hup huq he u₀ c)
  have hΦ_tmul : ∀ (m : M) (a : F₁),
      Φ (m ⊗ₜ[L] a) = algebraMap L F' (ψ m) * chainFieldBaseChange hE O hup huq he u₀ a :=
    fun m a ↦ tensorRingHom_tmul _ _ _ _ _ m a
  have hΦ_m : ∀ m : M, Φ (m ⊗ₜ[L] (1 : F₁)) = algebraMap L F' (ψ m) := fun m ↦ by
    rw [hΦ_tmul, map_one, mul_one]
  have hΦ_a : ∀ a : F₁, Φ ((1 : M) ⊗ₜ[L] a) = chainFieldBaseChange hE O hup huq he u₀ a :=
    fun a ↦ by rw [hΦ_tmul, map_one, map_one, one_mul]
  let bM := Module.finBasis L M
  let dM := Module.finrank L M
  have hM_repr : ∀ z : M ⊗[L] F₁, ∃ a : Fin dM → F₁, z = ∑ j : Fin dM, bM j ⊗ₜ[L] a j := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul m a =>
      refine ⟨fun j ↦ (bM.repr m j) • a, ?_⟩
      calc m ⊗ₜ[L] a = (∑ j : Fin dM, bM.repr m j • bM j) ⊗ₜ[L] a := by rw [bM.sum_repr]
        _ = ∑ j : Fin dM, (bM.repr m j • bM j) ⊗ₜ[L] a := TensorProduct.sum_tmul _ _ _
        _ = ∑ j : Fin dM, bM j ⊗ₜ[L] (bM.repr m j • a) :=
            Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
    | add x y hx hy =>
      obtain ⟨ax, rfl⟩ := hx
      obtain ⟨ay, rfl⟩ := hy
      refine ⟨fun j ↦ ax j + ay j, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.tmul_add _ _ _).symm
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a, rfl⟩ := hM_repr z
    rw [map_sum] at hz
    have hz' : ∑ j : Fin dM,
        algebraMap L F' (ψ (bM j)) * chainFieldBaseChange hE O hup huq he u₀ (a j) = 0 := by
      simpa only [hΦ_tmul] using hz
    have hli_ψb : ∀ l : Fin dM → L,
        (∑ j : Fin dM, laurentSubst he u₀ (l j) * ψ (bM j) = 0) → ∀ j, l j = 0 := by
      intro l hl
      have h0 : ψ (∑ j : Fin dM, l j • bM j) = 0 := by
        rw [map_sum]
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hl
        rw [Algebra.smul_def, map_mul, hψ_L]
      have hsum0 : ∑ j : Fin dM, l j • bM j = 0 := (map_eq_zero ψ).mp h0
      exact Fintype.linearIndependent_iff.mp bM.linearIndependent l hsum0
    have ha0 := PaperLib.AlgebraicGeometry.linearDisjoint_chainField_twisted
      hE O hup huq hgE hOp hOq hpq he u₀ hli_ψb hz'
    simp [ha0]
  have hΦ_disj : ∀ {k : ℕ} {v : Fin k → M ⊗[L] F₁},
      LinearIndependent M v → LinearIndependent L (fun r ↦ Φ (v r)) := by
    intro k v hli
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose a ha using fun r : Fin k ↦ hM_repr (v r)
    let _ : Algebra M L := ψ.toAlgebra
    let W : Submodule M L := Submodule.span M (Set.range c)
    have hW_fg : W.FG :=
      ⟨Finset.univ.image c, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
    have _ : FiniteDimensional M W := Module.Finite.iff_fg.mpr hW_fg
    let bW := Module.finBasis M W
    let nW := Module.finrank M W
    have hc_repr : ∀ r : Fin k, c r =
        ∑ s : Fin nW, ψ (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s) * (bW s : L) :=
      fun r ↦ by
        have h := congrArg W.subtype (bW.sum_repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩).symm
        rw [map_sum] at h
        exact h.trans (Finset.sum_congr rfl fun s _ ↦ rfl)
    let ePair : Fin nW × Fin dM ≃ Fin (nW * dM) := finProdFinEquiv
    let cPair : Fin (nW * dM) → L := fun idx ↦
      let sj := ePair.symm idx
      ψ (bM sj.2) * (bW sj.1 : L)
    have hcPair_li : ∀ l : Fin (nW * dM) → L,
        (∑ idx, laurentSubst he u₀ (l idx) * cPair idx = 0) → ∀ idx, l idx = 0 := by
      intro l hl
      have hsum_M : ∑ s : Fin nW,
          (∑ j : Fin dM, l (ePair (s, j)) • bM j) • (bW s : L) = 0 := by
        have h1 : ∑ s : Fin nW, ∑ j : Fin dM,
            laurentSubst he u₀ (l (ePair (s, j))) * (ψ (bM j) * (bW s : L)) = 0 := by
          have h2 := (Equiv.sum_comp ePair fun idx ↦
            laurentSubst he u₀ (l idx) * cPair idx).trans hl
          rw [Fintype.sum_prod_type] at h2
          simpa only [cPair, Equiv.symm_apply_apply] using h2
        refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h1
        rw [Algebra.smul_def, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, map_mul]
        change ψ (algebraMap L M (l (ePair (s, j)))) * ψ (bM j) * (bW s : L) = _
        rw [hψ_L, mul_assoc]
      have hW_li : LinearIndependent M (fun s : Fin nW ↦ (bW s : L)) :=
        bW.linearIndependent.map' W.subtype (Submodule.ker_subtype _)
      have hs0 := Fintype.linearIndependent_iff.mp hW_li _ hsum_M
      intro idx
      have h0 := Fintype.linearIndependent_iff.mp bM.linearIndependent _ (hs0 (ePair.symm idx).1)
        (ePair.symm idx).2
      simpa using h0
    let coeffA : Fin (nW * dM) → F₁ := fun idx ↦
      let sj := ePair.symm idx
      ∑ r : Fin k, ∑ j' : Fin dM,
        bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ sj.1 * bM j') sj.2 • a r j'
    have hcoeff_sum : ∑ idx : Fin (nW * dM),
        algebraMap L F' (cPair idx) *
          chainFieldBaseChange hE O hup huq he u₀ (coeffA idx) = 0 := by
      have hstep1 : ∑ r : Fin k, c r • Φ (v r) =
          ∑ idx : Fin (nW * dM), algebraMap L F' (cPair idx) *
            chainFieldBaseChange hE O hup huq he u₀ (coeffA idx) := by
        have hLHS : ∀ r : Fin k, c r • Φ (v r) =
            ∑ s : Fin nW, ∑ j : Fin dM,
              algebraMap L F' (ψ (bM j) * (bW s : L)) *
                chainFieldBaseChange hE O hup huq he u₀
                  (∑ j' : Fin dM,
                    bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j •
                      a r j') := by
          intro r
          rw [ha r, map_sum, Algebra.smul_def]
          conv_lhs => rw [hc_repr r]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          have hinner : ∀ j' : Fin dM,
              algebraMap L F'
                (ψ (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s) * (bW s : L)) *
                Φ (bM j' ⊗ₜ[L] a r j') =
              ∑ j : Fin dM,
                algebraMap L F' (ψ (bM j) * (bW s : L)) *
                  chainFieldBaseChange hE O hup huq he u₀
                    (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j •
                      a r j') := by
            intro j'
            rw [hΦ_tmul, ← mul_assoc, ← map_mul]
            have hmul_M : ψ (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s) *
                (bW s : L) * ψ (bM j') =
                ∑ j : Fin dM,
                  laurentSubst he u₀
                    (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j) *
                  (ψ (bM j) * (bW s : L)) := by
              have hrep := bM.sum_repr
                (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j')
              have hψeq : ψ (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') =
                  ∑ j : Fin dM,
                    laurentSubst he u₀
                      (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j) *
                    ψ (bM j) := by
                conv_lhs => rw [← hrep]
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Algebra.smul_def, map_mul, hψ_L]
              calc ψ (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s) *
                    (bW s : L) * ψ (bM j')
                  = ψ (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') * (bW s : L) := by
                      rw [map_mul]; ring
                _ = (∑ j : Fin dM, laurentSubst he u₀
                      (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j) *
                      ψ (bM j)) * (bW s : L) := by rw [hψeq]
                _ = _ := by
                    rw [Finset.sum_mul]
                    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
            rw [hmul_M, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Algebra.smul_def, map_mul (chainFieldBaseChange hE O hup huq he u₀)]
            have hsc : chainFieldBaseChange hE O hup huq he u₀
                (algebraMap L F₁
                  (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j)) =
                algebraMap L F' (laurentSubst he u₀
                  (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j)) :=
              chainFieldBaseChange_scalar hE O hup huq he u₀ _
            rw [hsc, map_mul]; ring
          rw [Finset.sum_congr rfl fun j' _ ↦ hinner j', Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun r _ ↦ hLHS r, Finset.sum_comm]
        rw [← Equiv.sum_comp ePair (fun idx ↦ algebraMap L F' (cPair idx) *
          chainFieldBaseChange hE O hup huq he u₀ (coeffA idx)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [cPair, coeffA, Equiv.symm_apply_apply, map_sum, Finset.mul_sum]
      rw [← hstep1, hc]
    have hcoeff0 := PaperLib.AlgebraicGeometry.linearDisjoint_chainField_twisted
      hE O hup huq hgE hOp hOq hpq he u₀
      hcPair_li hcoeff_sum
    have hcomb0 : ∀ s : Fin nW,
        ∑ r : Fin k, bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s • v r = 0 := by
      intro s
      have hrepr : ∑ r : Fin k, bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s • v r =
          ∑ j : Fin dM, bM j ⊗ₜ[L] coeffA (ePair (s, j)) := by
        have hterm : ∀ r : Fin k,
            bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s • v r =
              ∑ j : Fin dM, bM j ⊗ₜ[L]
                (∑ j' : Fin dM,
                  bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j •
                    a r j') := fun r ↦ by
          rw [ha r, Finset.smul_sum]
          have h1 : ∀ j' : Fin dM,
              bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s • (bM j' ⊗ₜ[L] a r j') =
                ∑ j : Fin dM, bM j ⊗ₜ[L]
                  (bM.repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') j •
                    a r j') := fun j' ↦ by
            change (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j') ⊗ₜ[L] a r j' = _
            conv_lhs =>
              rw [← bM.sum_repr (bW.repr ⟨c r, Submodule.subset_span ⟨r, rfl⟩⟩ s * bM j')]
            rw [TensorProduct.sum_tmul]
            exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
          rw [Finset.sum_congr rfl fun j' _ ↦ h1 j', Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.tmul_sum]
        rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [coeffA, Equiv.symm_apply_apply, TensorProduct.tmul_sum]
      rw [hrepr]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hcoeff0 (ePair (s, j)), TensorProduct.tmul_zero]
    intro r
    rw [hc_repr r]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have h0 := Fintype.linearIndependent_iff.mp hli _ (hcomb0 s) r
    rw [h0, map_zero, zero_mul]
  exact ⟨Φ, hΦ_m, hΦ_a, hΦ_inj, hΦ_disj⟩

/-- If `Ω / L` is algebraic and `M ⊗[L] F₁` is a domain for every finite subextension `M / L`
inside `Ω`, then `Ω ⊗[L] F₁` is a field. -/
theorem tensor_algClosed_isField {L Ω F₁ : Type u} [Field L] [Field Ω] [Algebra L Ω]
    [Algebra.IsAlgebraic L Ω] [Field F₁] [Algebra L F₁]
    (hdom : ∀ (M : IntermediateField L Ω) [FiniteDimensional L M], IsDomain (M ⊗[L] F₁)) :
    IsField (Ω ⊗[L] F₁) := by
  classical
  have hmap_M : ∀ (M : IntermediateField L Ω),
      Function.Injective (Algebra.TensorProduct.map M.val (AlgHom.id L F₁)) := fun M ↦
    tensorMap_injective_of_injective M.val Subtype.val_injective
  have hnt : Nontrivial (Ω ⊗[L] F₁) := by
    let M₀ : IntermediateField L Ω := ⊥
    have _ : FiniteDimensional L M₀ :=
      (IntermediateField.botEquiv L Ω).symm.toLinearEquiv.finiteDimensional
    have _ : IsDomain (M₀ ⊗[L] F₁) := hdom M₀
    exact ⟨⟨(1 : Ω ⊗[L] F₁), 0, fun h0 ↦
      one_ne_zero (hmap_M M₀ (by rw [map_one, map_zero, h0]))⟩⟩
  have hexM : ∀ z : Ω ⊗[L] F₁,
      ∃ (M : IntermediateField L Ω) (_ : FiniteDimensional L M) (zM : M ⊗[L] F₁),
        Algebra.TensorProduct.map M.val (AlgHom.id L F₁) zM = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      let M := IntermediateField.adjoin L ({c} : Set Ω)
      have hfdM : FiniteDimensional L M :=
        IntermediateField.finiteDimensional_adjoin fun x _ ↦
          Algebra.IsIntegral.isIntegral (R := L) x
      exact ⟨M, hfdM, ⟨c, IntermediateField.subset_adjoin L _ (Set.mem_singleton c)⟩ ⊗ₜ[L] a, rfl⟩
    | add x y ihx ihy =>
      obtain ⟨Mx, hfdx, zx, rfl⟩ := ihx
      obtain ⟨My, hfdy, zy, rfl⟩ := ihy
      let M := Mx ⊔ My
      have hfdM : FiniteDimensional L M := by
        have _ : FiniteDimensional L Mx := hfdx
        have _ : FiniteDimensional L My := hfdy
        have hbx := Module.finBasis L Mx
        have hby := Module.finBasis L My
        have hS : M = IntermediateField.adjoin L
            ((Set.range fun i ↦ (hbx i : Ω)) ∪ (Set.range fun j ↦ (hby j : Ω))) := by
          refine le_antisymm (sup_le ?_ ?_) (IntermediateField.adjoin_le_iff.mpr ?_)
          · intro w hw
            have hsum : w = ∑ i, hbx.repr ⟨w, hw⟩ i • (hbx i : Ω) := by
              have h := congrArg Mx.toSubmodule.subtype (hbx.sum_repr ⟨w, hw⟩).symm
              rw [map_sum] at h; exact h
            rw [hsum]
            exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _
              (IntermediateField.subset_adjoin L _ (Or.inl ⟨i, rfl⟩)) _
          · intro w hw
            have hsum : w = ∑ j, hby.repr ⟨w, hw⟩ j • (hby j : Ω) := by
              have h := congrArg My.toSubmodule.subtype (hby.sum_repr ⟨w, hw⟩).symm
              rw [map_sum] at h; exact h
            rw [hsum]
            exact Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _
              (IntermediateField.subset_adjoin L _ (Or.inr ⟨j, rfl⟩)) _
          · rintro w (⟨i, rfl⟩ | ⟨j, rfl⟩)
            · exact (le_sup_left : Mx ≤ M) (hbx i).2
            · exact (le_sup_right : My ≤ M) (hby j).2
        rw [hS]
        exact IntermediateField.finiteDimensional_adjoin fun w _ ↦
          Algebra.IsIntegral.isIntegral (R := L) w
      let ix : Mx →ₐ[L] M := IntermediateField.inclusion le_sup_left
      let iy : My →ₐ[L] M := IntermediateField.inclusion le_sup_right
      refine ⟨M, hfdM, Algebra.TensorProduct.map ix (AlgHom.id L F₁) zx +
        Algebra.TensorProduct.map iy (AlgHom.id L F₁) zy, ?_⟩
      rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
      rfl
  refine ⟨⟨(1 : Ω ⊗[L] F₁), 0, one_ne_zero⟩, mul_comm, fun {z} hz ↦ ?_⟩
  obtain ⟨M, hfdM, zM, rfl⟩ := hexM z
  have _ : FiniteDimensional L M := hfdM
  have hzM_ne : zM ≠ 0 := fun h0 ↦ hz (by rw [h0, map_zero])
  have _ : IsDomain (M ⊗[L] F₁) := hdom M
  let _ : Algebra F₁ (M ⊗[L] F₁) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  have _ : FiniteDimensional F₁ (M ⊗[L] F₁) := by
    let bM := Module.finBasis L M
    refine Module.Finite.of_surjective
      (Fintype.linearCombination F₁ fun i ↦ bM i ⊗ₜ[L] (1 : F₁)) fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul m a =>
      refine ⟨fun i ↦ algebraMap L F₁ (bM.repr m i) * a, ?_⟩
      rw [Fintype.linearCombination_apply]
      calc ∑ i, (algebraMap L F₁ (bM.repr m i) * a) • (bM i ⊗ₜ[L] (1 : F₁))
          = ∑ i, (bM.repr m i • bM i) ⊗ₜ[L] a := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ((1 : M) ⊗ₜ[L] (algebraMap L F₁ (bM.repr m i) * a)) *
              (bM i ⊗ₜ[L] (1 : F₁)) = _
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← Algebra.smul_def,
              TensorProduct.smul_tmul]
        _ = m ⊗ₜ[L] a := by rw [← TensorProduct.sum_tmul, bM.sum_repr]
    | add x y hx hy =>
      obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
      exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
  let mulZ : (M ⊗[L] F₁) →ₗ[F₁] (M ⊗[L] F₁) :=
    { toFun := fun x ↦ zM * x
      map_add' := mul_add zM
      map_smul' := fun c x ↦ by
        change zM * (((1 : M) ⊗ₜ[L] c) * x) = ((1 : M) ⊗ₜ[L] c) * (zM * x)
        ring }
  have hmul_surj : Function.Surjective mulZ :=
    LinearMap.injective_iff_surjective.mp fun a b hab ↦ mul_left_cancel₀ hzM_ne hab
  obtain ⟨wM, hwM⟩ := hmul_surj 1
  exact ⟨Algebra.TensorProduct.map M.val (AlgHom.id L F₁) wM, by
    rw [← map_mul, show zM * wM = 1 from hwM, map_one]⟩

/-- The canonical inclusion `a ↦ (1 : Ω) ⊗ₜ[L] a` from `F₁` into `Ω ⊗[L] F₁` is linearly disjoint:
it sends `L`-linearly independent tuples to `Ω`-linearly independent tuples. -/
theorem tensor_includeRight_linearDisjoint {L Ω F₁ : Type u} [Field L] [Field Ω] [Algebra L Ω]
    [Field F₁] [Algebra L F₁] {n : ℕ} {b : Fin n → F₁} (hli : LinearIndependent L b) :
    LinearIndependent Ω (fun j : Fin n ↦ (1 : Ω) ⊗ₜ[L] b j) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let W : Submodule L Ω := Submodule.span L (Set.range c)
  have hW_fg : W.FG :=
    ⟨Finset.univ.image c, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have _ : FiniteDimensional L W := Module.Finite.iff_fg.mpr hW_fg
  let bW := Module.finBasis L W
  let nW := Module.finrank L W
  have hc_sum : ∀ j : Fin n, c j = ∑ s : Fin nW,
      bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s • (bW s : Ω) := fun j ↦ by
    have h := congrArg W.subtype (bW.sum_repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩).symm
    rw [map_sum] at h; exact h
  have hsum : ∑ s : Fin nW, (bW s : Ω) ⊗ₜ[L]
      (∑ j : Fin n, bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s • b j) = 0 := by
    have h1 : ∀ j : Fin n, c j • ((1 : Ω) ⊗ₜ[L] b j) =
        ∑ s : Fin nW, (bW s : Ω) ⊗ₜ[L]
          (bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s • b j) := fun j ↦ by
      have hsm : c j • ((1 : Ω) ⊗ₜ[L] b j) = c j ⊗ₜ[L] b j := by
        change (c j • (1 : Ω)) ⊗ₜ[L] b j = _; rw [smul_eq_mul, mul_one]
      rw [hsm]
      conv_lhs => rw [hc_sum j]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun s _ ↦ TensorProduct.smul_tmul _ _ _
    have h2 : ∑ j : Fin n, c j • ((1 : Ω) ⊗ₜ[L] b j) = 0 := hc
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_comm] at h2
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h2
    exact TensorProduct.tmul_sum (bW s : Ω) _ _
  have hs0 : ∀ s : Fin nW,
      ∑ j : Fin n, bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s • b j = 0 := by
    intro s
    obtain ⟨f, hf⟩ := (bW.coord s).exists_extend
    have hfs : f (bW s : Ω) = 1 := by
      have h := LinearMap.congr_fun hf (bW s)
      change f (bW s : Ω) = bW.repr (bW s) s at h
      rw [h, bW.repr_self, Finsupp.single_eq_same]
    have hfne : ∀ s' : Fin nW, s' ≠ s → f (bW s' : Ω) = 0 := fun s' hne ↦ by
      have h := LinearMap.congr_fun hf (bW s')
      change f (bW s' : Ω) = bW.repr (bW s') s at h
      rw [h, bW.repr_self, Finsupp.single_eq_of_ne hne.symm]
    have hmap := congrArg (TensorProduct.map f LinearMap.id) hsum
    rw [map_sum, map_zero] at hmap
    have hsingle : ∑ s' : Fin nW,
        (f (bW s' : Ω)) ⊗ₜ[L]
          (∑ j : Fin n, bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s' • b j) =
        (1 : L) ⊗ₜ[L]
          (∑ j : Fin n, bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s • b j) := by
      rw [← hfs]
      refine Finset.sum_eq_single s (fun s' _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ s) hnot)
      rw [hfne s' hne, TensorProduct.zero_tmul]
    have hmap' : ∑ s' : Fin nW,
        (f (bW s' : Ω)) ⊗ₜ[L]
          (∑ j : Fin n, bW.repr ⟨c j, Submodule.subset_span ⟨j, rfl⟩⟩ s' • b j) = 0 := hmap
    rw [hsingle] at hmap'
    have h0 := congrArg (TensorProduct.lid L F₁) hmap'
    simpa using h0
  intro j
  rw [hc_sum j]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Fintype.linearIndependent_iff.mp hli _ (hs0 s) j, zero_smul]

/-- When `F_Ω := Ω ⊗[L] F₁` is a field and `x₁ ∈ F₁` is transcendental over `L`, `x_Ω := 1 ⊗ₜ x₁`
is transcendental over `Ω`, `F_Ω` is a function field over `Ω`, and
`deg(poles x_Ω) = deg(poles x₁)`. -/
theorem tensor_functionField_and_deg_poles {L Ω F₁ : Type u} [Field L] [Field Ω] [Algebra L Ω]
    [Field F₁] [Algebra L F₁] (hF₁ : IsFunctionField L F₁)
    (hField : IsField (Ω ⊗[L] F₁)) {x₁ : F₁} (hx₁_tr : ¬ IsAlgebraic L x₁) :
    let _ : Field (Ω ⊗[L] F₁) := hField.toField
    let x_Ω : Ω ⊗[L] F₁ := (1 : Ω) ⊗ₜ[L] x₁
    have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
    ∃ (hF_Ω : IsFunctionField Ω (Ω ⊗[L] F₁)),
      ¬ IsAlgebraic Ω x_Ω ∧
      (Divisor.poles hF_Ω (Units.mk0 x_Ω (by
        intro h0
        have hli1 : LinearIndependent L (fun _ : Fin 1 ↦ x₁) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc i
          rw [Fin.eq_zero i]
          simp only [Fin.sum_univ_one, Algebra.smul_def] at hc
          exact (map_eq_zero (algebraMap L F₁)).mp ((mul_eq_zero.mp hc).resolve_right hx₁_ne)
        have hli := tensor_includeRight_linearDisjoint (Ω := Ω) hli1
        exact (hli.ne_zero ⟨0, Nat.zero_lt_one⟩) h0))).degree =
        (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := by
  classical
  let _ : Field (Ω ⊗[L] F₁) := hField.toField
  let ι_Ω : F₁ →+* (Ω ⊗[L] F₁) := Algebra.TensorProduct.includeRight.toRingHom
  have hι_Ω_alg : ∀ c : L, ι_Ω (algebraMap L F₁ c) = algebraMap Ω (Ω ⊗[L] F₁) (algebraMap L Ω c) :=
    fun c ↦ by
      change (1 : Ω) ⊗ₜ[L] (algebraMap L F₁ c) = (algebraMap L Ω c) ⊗ₜ[L] (1 : F₁)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let x_Ω : Ω ⊗[L] F₁ := ι_Ω x₁
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
  have hx_Ω_ne : x_Ω ≠ 0 := (map_ne_zero ι_Ω).mpr hx₁_ne
  have hx_Ω_tr : ¬ IsAlgebraic Ω x_Ω := by
    intro halg
    obtain ⟨pPoly, hp_ne, hp_eval⟩ := halg
    let d := pPoly.natDegree + 1
    have hli_pow : LinearIndependent L (fun i : Fin d ↦ x₁ ^ i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let qPoly : Polynomial L := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.1
      have hq_eval : Polynomial.aeval x₁ qPoly = 0 := by
        simp only [qPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        simpa only [Algebra.smul_def] using hc
      have hq0 : qPoly = 0 := by
        by_contra hqne; exact hx₁_tr ⟨qPoly, hqne, hq_eval⟩
      intro i
      have hi : (Polynomial.lcoeff L i.1) qPoly = 0 := by rw [hq0, map_zero]
      dsimp only [qPoly] at hi
      rw [map_sum] at hi
      rw [Finset.sum_eq_single i
        (fun j _ hne ↦ by
          change (Polynomial.C (c j) * Polynomial.X ^ j.1).coeff i.1 = 0
          rw [Polynomial.coeff_C_mul_X_pow]
          have : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [this])
        (fun hnot ↦ absurd (Finset.mem_univ i) hnot)] at hi
      change (Polynomial.C (c i) * Polynomial.X ^ i.1).coeff i.1 = 0 at hi
      simpa [Polynomial.coeff_C_mul_X_pow] using hi
    have hli_Ω := tensor_includeRight_linearDisjoint (Ω := Ω) hli_pow
    have hsum0 : ∑ i : Fin d, pPoly.coeff i.1 • ((1 : Ω) ⊗ₜ[L] (x₁ ^ i.1)) = 0 := by
      have h1 : Polynomial.aeval x_Ω pPoly =
          ∑ i : Fin d, pPoly.coeff i.1 • ((1 : Ω) ⊗ₜ[L] (x₁ ^ i.1)) := by
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self pPoly.natDegree),
          ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpow : x_Ω ^ j.1 = (1 : Ω) ⊗ₜ[L] (x₁ ^ j.1) := (map_pow ι_Ω x₁ j.1).symm
        change pPoly.coeff j.1 • x_Ω ^ j.1 = _
        rw [hpow]
      rw [← h1, hp_eval]
    have hall0 := Fintype.linearIndependent_iff.mp hli_Ω _ hsum0
    apply hp_ne
    ext j
    by_cases hj : j < d
    · exact hall0 ⟨j, hj⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have _ : FiniteDimensional L⟮x₁⟯ F₁ := hF₁.finiteDimensional_adjoin hx₁_tr
  let bF₁ := Module.finBasis L⟮x₁⟯ F₁
  let dF := Module.finrank L⟮x₁⟯ F₁
  have hlc_surj : Function.Surjective
      (Fintype.linearCombination Ω⟮x_Ω⟯ fun j : Fin dF ↦ ι_Ω (bF₁ j)) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      have ha_repr : a = ∑ j : Fin dF, (bF₁.repr a j : F₁) * bF₁ j := by
        simpa [Algebra.smul_def] using (bF₁.sum_repr a).symm
      have hcoeff_mem : ∀ j : Fin dF, ι_Ω (bF₁.repr a j : F₁) ∈ Ω⟮x_Ω⟯ := fun j ↦ by
        have hmem : (bF₁.repr a j : F₁) ∈ L⟮x₁⟯ := (bF₁.repr a j).2
        have hle : L⟮x₁⟯ ≤ (Ω⟮x_Ω⟯.toSubfield.comap ι_Ω).toIntermediateField (fun r ↦ by
            change ι_Ω (algebraMap L F₁ r) ∈ Ω⟮x_Ω⟯
            rw [hι_Ω_alg r]
            exact Ω⟮x_Ω⟯.algebraMap_mem _) := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ rfl
          exact IntermediateField.mem_adjoin_simple_self Ω x_Ω
        exact hle hmem
      refine ⟨fun j ↦ ⟨algebraMap Ω (Ω ⊗[L] F₁) c * ι_Ω (bF₁.repr a j : F₁),
          Ω⟮x_Ω⟯.mul_mem (Ω⟮x_Ω⟯.algebraMap_mem c) (hcoeff_mem j)⟩, ?_⟩
      rw [Fintype.linearCombination_apply]
      calc ∑ j : Fin dF, (algebraMap Ω (Ω ⊗[L] F₁) c * ι_Ω (bF₁.repr a j : F₁)) * ι_Ω (bF₁ j)
          = algebraMap Ω (Ω ⊗[L] F₁) c * ι_Ω (∑ j : Fin dF, (bF₁.repr a j : F₁) * bF₁ j) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
        _ = algebraMap Ω (Ω ⊗[L] F₁) c * ι_Ω a := by rw [← ha_repr]
        _ = c ⊗ₜ[L] a := by
            change (c ⊗ₜ[L] (1 : F₁)) * ((1 : Ω) ⊗ₜ[L] a) = c ⊗ₜ[L] a
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy
      exact ⟨cx + cy, by rw [map_add, hcx, hcy]⟩
  have _ : FiniteDimensional Ω⟮x_Ω⟯ (Ω ⊗[L] F₁) := Module.Finite.of_surjective _ hlc_surj
  have hF_Ω : IsFunctionField Ω (Ω ⊗[L] F₁) := IsFunctionField.of_finiteDimensional_adjoin hx_Ω_tr
  have hli_bF₁_Ω : LinearIndependent Ω⟮x_Ω⟯ (fun j : Fin dF ↦ ι_Ω (bF₁ j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly_rat : ∀ j : Fin dF, ∃ p q : Polynomial Ω, q ≠ 0 ∧
        (c j : Ω ⊗[L] F₁) * Polynomial.aeval x_Ω q = Polynomial.aeval x_Ω p := fun j ↦ by
      have hmem := (c j).2
      rw [IntermediateField.mem_adjoin_simple_iff] at hmem
      obtain ⟨p, q, heq⟩ := hmem
      by_cases hq0 : q = 0
      · refine ⟨0, 1, one_ne_zero, ?_⟩
        simp [heq, hq0]
      · refine ⟨p, q, hq0, ?_⟩
        have hq_eval : Polynomial.aeval x_Ω q ≠ 0 := fun h0 ↦ hx_Ω_tr ⟨q, hq0, h0⟩
        rw [heq, div_mul_cancel₀ _ hq_eval]
    choose pC qC hqC_ne hqC_eq using hpoly_rat
    let Q_all : Polynomial Ω := ∏ j : Fin dF, qC j
    have hQ_ne : Q_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqC_ne j
    let P_all : Fin dF → Polynomial Ω := fun j ↦
      pC j * ∏ j' ∈ Finset.univ.erase j, qC j'
    have hP_eq : ∀ j : Fin dF, (c j : Ω ⊗[L] F₁) * Polynomial.aeval x_Ω Q_all =
        Polynomial.aeval x_Ω (P_all j) := fun j ↦ by
      have hQsplit : Q_all = qC j * ∏ j' ∈ Finset.univ.erase j, qC j' :=
        (Finset.mul_prod_erase Finset.univ qC (Finset.mem_univ j)).symm
      rw [hQsplit, map_mul, ← mul_assoc, hqC_eq j, ← map_mul]
    have hsumP : ∑ j : Fin dF, Polynomial.aeval x_Ω (P_all j) * ι_Ω (bF₁ j) = 0 := by
      calc ∑ j : Fin dF, Polynomial.aeval x_Ω (P_all j) * ι_Ω (bF₁ j)
          = Polynomial.aeval x_Ω Q_all * ∑ j : Fin dF, (c j : Ω ⊗[L] F₁) * ι_Ω (bF₁ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← hP_eq j]; ring
        _ = 0 := by
            have hc' : ∑ j : Fin dF, (c j : Ω ⊗[L] F₁) * ι_Ω (bF₁ j) = 0 := hc
            rw [hc', mul_zero]
    let D_max : ℕ := Finset.univ.sup fun j : Fin dF ↦ (P_all j).natDegree + 1
    let eIdx : Fin dF × Fin D_max ≃ Fin (dF * D_max) := finProdFinEquiv
    have hli_prod : LinearIndependent L (fun idx : Fin (dF * D_max) ↦
        x₁ ^ (eIdx.symm idx).2.1 * bF₁ (eIdx.symm idx).1) := by
      rw [Fintype.linearIndependent_iff]
      intro l hl
      have hsum_F₁ : ∑ j : Fin dF,
          (∑ t : Fin D_max, algebraMap L F₁ (l (eIdx (j, t))) * x₁ ^ t.1) * bF₁ j = 0 := by
        have h1 : ∑ j : Fin dF, ∑ t : Fin D_max,
            l (eIdx (j, t)) • (x₁ ^ t.1 * bF₁ j) = 0 := by
          have h2 := (Equiv.sum_comp eIdx fun idx ↦
            l idx • (x₁ ^ (eIdx.symm idx).2.1 * bF₁ (eIdx.symm idx).1)).trans hl
          rw [Fintype.sum_prod_type] at h2
          simpa only [Equiv.symm_apply_apply] using h2
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by rw [Algebra.smul_def, mul_assoc]
      have hcoeff_in : ∀ j : Fin dF,
          (∑ t : Fin D_max, algebraMap L F₁ (l (eIdx (j, t))) * x₁ ^ t.1) ∈ L⟮x₁⟯ := fun j ↦
        Subalgebra.sum_mem _ fun t _ ↦ Subalgebra.mul_mem _ (L⟮x₁⟯.algebraMap_mem _)
          (Subalgebra.pow_mem _ (IntermediateField.mem_adjoin_simple_self L x₁) _)
      have hcomb : ∑ j : Fin dF,
          (⟨∑ t : Fin D_max, algebraMap L F₁ (l (eIdx (j, t))) * x₁ ^ t.1, hcoeff_in j⟩ :
            L⟮x₁⟯) • bF₁ j = 0 := hsum_F₁
      have hj0 := Fintype.linearIndependent_iff.mp bF₁.linearIndependent _ hcomb
      intro idx
      let qPoly : Polynomial L :=
        ∑ t : Fin D_max, Polynomial.C (l (eIdx ((eIdx.symm idx).1, t))) * Polynomial.X ^ t.1
      have hpoly0 : Polynomial.aeval x₁ qPoly = 0 := by
        simpa [qPoly, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] using
          congrArg Subtype.val (hj0 (eIdx.symm idx).1)
      have hq0 : qPoly = 0 := by
        by_contra hne; exact hx₁_tr ⟨qPoly, hne, hpoly0⟩
      have hcoeff : (Polynomial.lcoeff L (eIdx.symm idx).2.1) qPoly = 0 := by rw [hq0, map_zero]
      dsimp only [qPoly] at hcoeff
      rw [map_sum] at hcoeff
      rw [Finset.sum_eq_single (eIdx.symm idx).2
        (fun t _ hne ↦ by
          change (Polynomial.C (l (eIdx ((eIdx.symm idx).1, t))) * Polynomial.X ^ t.1).coeff
            (eIdx.symm idx).2.1 = 0
          rw [Polynomial.coeff_C_mul_X_pow]
          have : (eIdx.symm idx).2.1 ≠ t.1 := fun h ↦ hne (Fin.ext h.symm)
          simp [this])
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hcoeff
      change (Polynomial.C (l (eIdx ((eIdx.symm idx).1, (eIdx.symm idx).2))) *
        Polynomial.X ^ (eIdx.symm idx).2.1).coeff (eIdx.symm idx).2.1 = 0 at hcoeff
      simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
    have hli_Ω := tensor_includeRight_linearDisjoint (Ω := Ω) hli_prod
    have hsum_Ω : ∑ idx : Fin (dF * D_max),
        (P_all (eIdx.symm idx).1).coeff (eIdx.symm idx).2.1 •
          ((1 : Ω) ⊗ₜ[L] (x₁ ^ (eIdx.symm idx).2.1 * bF₁ (eIdx.symm idx).1)) = 0 := by
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsumP
      have hlt : (P_all j).natDegree < D_max :=
        Nat.lt_of_succ_le (Finset.le_sup (f := fun j ↦ (P_all j).natDegree + 1) (Finset.mem_univ j))
      rw [Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have htmul : (1 : Ω) ⊗ₜ[L] (x₁ ^ t.1 * bF₁ j) = x_Ω ^ t.1 * ι_Ω (bF₁ j) := by
        change ι_Ω (x₁ ^ t.1 * bF₁ j) = _
        rw [map_mul, map_pow]
      rw [Equiv.symm_apply_apply, htmul, Algebra.smul_def, Algebra.smul_def, mul_assoc]
    have hall0 := Fintype.linearIndependent_iff.mp hli_Ω _ hsum_Ω
    intro j
    apply Subtype.ext
    have hPj0 : P_all j = 0 := by
      ext t
      by_cases ht : t < D_max
      · simpa using hall0 (eIdx (j, ⟨t, ht⟩))
      · have hle : (P_all j).natDegree + 1 ≤ D_max :=
          Finset.le_sup (f := fun j ↦ (P_all j).natDegree + 1) (Finset.mem_univ j)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ_eval : Polynomial.aeval x_Ω Q_all ≠ 0 := fun h0 ↦ hx_Ω_tr ⟨Q_all, hQ_ne, h0⟩
    have hcQ := hP_eq j
    rw [hPj0, map_zero] at hcQ
    exact (mul_eq_zero.mp hcQ).resolve_right hQ_eval
  have hfinrank_eq : Module.finrank Ω⟮x_Ω⟯ (Ω ⊗[L] F₁) = dF := by
    refine le_antisymm ?_ ?_
    · have h := LinearMap.finrank_le_finrank_of_surjective hlc_surj
      rwa [Module.finrank_fin_fun] at h
    · have h := hli_bF₁_Ω.fintype_card_le_finrank
      simpa [Fintype.card_fin] using h
  refine ⟨hF_Ω, hx_Ω_tr, ?_⟩
  change (Divisor.poles hF_Ω (Units.mk0 x_Ω hx_Ω_ne)).degree = _
  rw [Divisor.degree_poles hF_Ω (Units.mk0 x_Ω hx_Ω_ne) hx_Ω_tr,
    Divisor.degree_poles hF₁ (Units.mk0 x₁ hx₁_ne) hx₁_tr]
  simp only [Units.val_mk0]
  exact congrArg Nat.cast hfinrank_eq

/-- Helper: descending a finite tuple of elements of `Ω ⊗[L] F₁` and their monic integral
equations over `Ω[x_Ω]` and `Ω[x_Ω⁻¹]` to a finite intermediate field `M / L`. -/
private theorem descend_poles_tuple_to_finite {L Ω F₁ : Type u} [Field L] [Field Ω] [Algebra L Ω]
    [Algebra.IsAlgebraic L Ω] [Field F₁] [Algebra L F₁]
    (hField : IsField (Ω ⊗[L] F₁))
    {x₁ : F₁} (hx₁_ne : x₁ ≠ 0) (m NΩ : ℕ)
    (v : let _ : Field (Ω ⊗[L] F₁) := hField.toField
      Fin NΩ → (Ω ⊗[L] F₁))
    (hv_mem : let _ : Field (Ω ⊗[L] F₁) := hField.toField
      let x_Ω : Ω ⊗[L] F₁ := (1 : Ω) ⊗ₜ[L] x₁
      ∀ r : Fin NΩ,
        v r ∈ integralClosure (Algebra.adjoin Ω {x_Ω}) (Ω ⊗[L] F₁) ∧
        x_Ω⁻¹ ^ m * v r ∈ integralClosure (Algebra.adjoin Ω {x_Ω⁻¹}) (Ω ⊗[L] F₁)) :
    let _ : Field (Ω ⊗[L] F₁) := hField.toField
    ∃ (M : IntermediateField L Ω) (_ : FiniteDimensional L M) (vM : Fin NΩ → M ⊗[L] F₁),
      (∀ r : Fin NΩ, Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (vM r) = v r) ∧
      (∀ {F' : Type u} [Field F'] [Algebra L F'] (hF' : IsFunctionField L F')
        (ψ : M →+* L) (ι' : F₁ →+* F') (Φ : M ⊗[L] F₁ →+* F'),
        (∀ c : M, Φ (c ⊗ₜ[L] (1 : F₁)) = algebraMap L F' (ψ c)) →
        (∀ a : F₁, Φ ((1 : M) ⊗ₜ[L] a) = ι' a) →
        ∀ r : Fin NΩ,
          Φ (vM r) ∈ riemannRochSpace
            (m • Divisor.poles hF' (Units.mk0 (ι' x₁) ((map_ne_zero ι').mpr hx₁_ne)))) := by
  classical
  let _ : Field (Ω ⊗[L] F₁) := hField.toField
  let ι_Ω : F₁ →+* (Ω ⊗[L] F₁) := Algebra.TensorProduct.includeRight.toRingHom
  let x_Ω : Ω ⊗[L] F₁ := ι_Ω x₁
  have hlift_el : ∀ z : Ω ⊗[L] F₁,
      ∃ (S : Finset Ω) (zS : IntermediateField.adjoin L (S : Set Ω) ⊗[L] F₁),
        Algebra.TensorProduct.map (IntermediateField.adjoin L (S : Set Ω)).val
          (AlgHom.id L F₁) zS = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      exact ⟨{c}, ⟨c, IntermediateField.subset_adjoin L _ (by simp)⟩ ⊗ₜ[L] a, rfl⟩
    | add x y hx hy =>
      obtain ⟨Sx, zx, rfl⟩ := hx
      obtain ⟨Sy, zy, rfl⟩ := hy
      have hsubx : IntermediateField.adjoin L (Sx : Set Ω) ≤
          IntermediateField.adjoin L ((Sx ∪ Sy : Finset Ω) : Set Ω) :=
        IntermediateField.adjoin_le_iff.mpr fun w hw ↦
          IntermediateField.subset_adjoin L _ (Finset.mem_union_left Sy hw)
      have hsuby : IntermediateField.adjoin L (Sy : Set Ω) ≤
          IntermediateField.adjoin L ((Sx ∪ Sy : Finset Ω) : Set Ω) :=
        IntermediateField.adjoin_le_iff.mpr fun w hw ↦
          IntermediateField.subset_adjoin L _ (Finset.mem_union_right Sx hw)
      let ix := IntermediateField.inclusion hsubx
      let iy := IntermediateField.inclusion hsuby
      refine ⟨Sx ∪ Sy, Algebra.TensorProduct.map ix (AlgHom.id L F₁) zx +
        Algebra.TensorProduct.map iy (AlgHom.id L F₁) zy, ?_⟩
      rw [map_add, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]; rfl
  choose Sv zv hzv using fun r : Fin NΩ ↦ hlift_el (v r)
  have hcoeff_poly : ∀ (u y : Ω ⊗[L] F₁), y ∈ Algebra.adjoin Ω {u} →
      ∃ P : Polynomial Ω, Polynomial.aeval u P = y := fun u y hy ↦ by
    rwa [Algebra.adjoin_singleton_eq_range_aeval Ω u] at hy
  have hextract : ∀ {u y : Ω ⊗[L] F₁}, y ∈ integralClosure (Algebra.adjoin Ω {u}) (Ω ⊗[L] F₁) →
      ∃ (d : ℕ) (P : Fin d → Polynomial Ω),
        y ^ d + ∑ i : Fin d, Polynomial.aeval u (P i) * y ^ i.1 = 0 := by
    intro u y hy
    obtain ⟨p, hpm, hpe⟩ := hy
    let d := p.natDegree
    choose P hP using fun i : Fin d ↦ hcoeff_poly u (p.coeff i.1).1 (p.coeff i.1).2
    refine ⟨d, P, ?_⟩
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hpm.coeff_natDegree, map_one, one_mul, add_comm] at hpe
    rw [← hpe]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (· * y ^ i.1) (hP i)
  choose d1 P1 hP1 using fun r : Fin NΩ ↦ hextract (hv_mem r).1
  choose d2 Q2 hQ2 using fun r : Fin NΩ ↦ hextract (hv_mem r).2
  let S_all : Finset Ω :=
    (Finset.univ.biUnion Sv) ∪
    (Finset.univ.biUnion fun r : Fin NΩ ↦
      Finset.univ.biUnion fun i : Fin (d1 r) ↦ (P1 r i).support.image (P1 r i).coeff) ∪
    (Finset.univ.biUnion fun r : Fin NΩ ↦
      Finset.univ.biUnion fun i : Fin (d2 r) ↦ (Q2 r i).support.image (Q2 r i).coeff)
  let M : IntermediateField L Ω := IntermediateField.adjoin L (S_all : Set Ω)
  have hfdM : FiniteDimensional L M :=
    IntermediateField.finiteDimensional_adjoin fun w _ ↦
      Algebra.IsIntegral.isIntegral (R := L) w
  have hSv_le : ∀ r : Fin NΩ, IntermediateField.adjoin L (Sv r : Set Ω) ≤ M := fun r ↦
    IntermediateField.adjoin_le_iff.mpr fun w hw ↦
      IntermediateField.subset_adjoin L _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hw⟩)))
  let vM : Fin NΩ → M ⊗[L] F₁ := fun r ↦
    Algebra.TensorProduct.map (IntermediateField.inclusion (hSv_le r)) (AlgHom.id L F₁) (zv r)
  have hvM_eq : ∀ r : Fin NΩ,
      Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (vM r) = v r := fun r ↦ by
    dsimp only [vM]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    exact hzv r
  have hinjM : Function.Injective (Algebra.TensorProduct.map M.val (AlgHom.id L F₁)) :=
    tensorMap_injective_of_injective M.val Subtype.val_injective
  refine ⟨M, hfdM, vM, hvM_eq, ?_⟩
  intro F' _ _ hF' ψ ι' Φ hΦm hΦa r
  have hxF_ne : ι' x₁ ≠ 0 := (map_ne_zero ι').mpr hx₁_ne
  rw [mem_riemannRochSpace_nsmul_poles_iff hF' hxF_ne]
  have hΦ_xM : Φ ((1 : M) ⊗ₜ[L] x₁) = ι' x₁ := hΦa x₁
  have hlift_poly : ∀ (P : Polynomial Ω),
      (∀ j ∈ P.support, P.coeff j ∈ S_all) →
      ∃ PM : Polynomial M, PM.map M.val.toRingHom = P := fun P hPS ↦ by
    let PM : Polynomial M := ∑ j ∈ P.support.attach,
      Polynomial.C ⟨P.coeff j.1, IntermediateField.subset_adjoin L _ (hPS j.1 j.2)⟩ *
        Polynomial.X ^ j.1
    refine ⟨PM, ?_⟩
    ext j
    rw [Polynomial.coeff_map]
    have hcoeff : PM.coeff j = (Polynomial.lcoeff M j) PM := rfl
    rw [hcoeff]
    dsimp only [PM]
    rw [map_sum]
    by_cases hj : j ∈ P.support
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · change M.val ((Polynomial.C (⟨P.coeff j,
          IntermediateField.subset_adjoin L _ (hPS j hj)⟩ : M) * Polynomial.X ^ j).coeff j) =
          P.coeff j
        simp
      · intro i _ hij
        change (Polynomial.C (⟨P.coeff i.1,
          IntermediateField.subset_adjoin L _ (hPS i.1 i.2)⟩ : M) * Polynomial.X ^ i.1).coeff j = 0
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : j ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    · rw [Finset.sum_eq_zero fun i _ ↦ by
        change (Polynomial.C (⟨P.coeff i.1,
          IntermediateField.subset_adjoin L _ (hPS i.1 i.2)⟩ : M) * Polynomial.X ^ i.1).coeff j = 0
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : j ≠ i.1 := fun h ↦ hj (h ▸ i.2)
        simp [hne], map_zero]
      exact (Polynomial.notMem_support_iff.mp hj).symm
  choose P1M hP1M using fun i : Fin (d1 r) ↦ hlift_poly (P1 r i) fun j hj ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩⟩))
  choose Q2M hQ2M using fun i : Fin (d2 r) ↦ hlift_poly (Q2 r i) fun j hj ↦
    Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩⟩)
  have hmap_aeval : ∀ (uM : M ⊗[L] F₁) (PM : Polynomial M),
      Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (Polynomial.aeval uM PM) =
        Polynomial.aeval (Algebra.TensorProduct.map M.val (AlgHom.id L F₁) uM)
          (PM.map M.val.toRingHom) := fun uM PM ↦ by
    induction PM using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
      rfl
  have hΦ_aeval : ∀ (uM : M ⊗[L] F₁) (PM : Polynomial M),
      Φ (Polynomial.aeval uM PM) = Polynomial.aeval (Φ uM) (PM.map ψ) := fun uM PM ↦ by
    induction PM using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [Polynomial.map_add, ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
      congr 1
      exact hΦm a
  constructor
  · have heqM : vM r ^ d1 r +
        ∑ i : Fin (d1 r), Polynomial.aeval ((1 : M) ⊗ₜ[L] x₁) (P1M i) * vM r ^ i.1 = 0 := by
      apply hinjM
      rw [map_add, map_pow, map_sum, map_zero, hvM_eq r]
      have hsum_eq : ∑ i : Fin (d1 r),
          Algebra.TensorProduct.map M.val (AlgHom.id L F₁)
            (Polynomial.aeval ((1 : M) ⊗ₜ[L] x₁) (P1M i) * vM r ^ i.1) =
          ∑ i : Fin (d1 r), Polynomial.aeval x_Ω (P1 r i) * v r ^ i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, hvM_eq r, hmap_aeval, hP1M i]; rfl
      rw [hsum_eq]; exact hP1 r
    have heqF' := congrArg Φ heqM
    rw [map_add, map_pow, map_sum, map_zero] at heqF'
    have hmemP1 : ∀ i : Fin (d1 r),
        Polynomial.aeval (ι' x₁) ((P1M i).map ψ) ∈ Algebra.adjoin L {ι' x₁} := fun i ↦ by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨(P1M i).map ψ, rfl⟩
    let polyF' : Polynomial (Algebra.adjoin L {ι' x₁}) :=
      Polynomial.X ^ d1 r + ∑ i : Fin (d1 r),
        Polynomial.C (⟨Polynomial.aeval (ι' x₁) ((P1M i).map ψ), hmemP1 i⟩ :
          Algebra.adjoin L {ι' x₁}) * Polynomial.X ^ i.1
    refine ⟨polyF', ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (d1 r))).mpr fun i _ ↦ ?_
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 _) (WithBot.coe_lt_coe.mpr i.2)
    · rw [← Polynomial.aeval_def]
      have hev : Polynomial.aeval (Φ (vM r)) polyF' = Φ (vM r) ^ d1 r +
          ∑ i : Fin (d1 r), Polynomial.aeval (ι' x₁) ((P1M i).map ψ) * Φ (vM r) ^ i.1 := by
        simp only [polyF', map_add, map_pow, map_sum, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X]
        rfl
      rw [hev]
      refine (congrArg (Φ (vM r) ^ d1 r + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)).trans heqF'
      rw [map_mul, map_pow, hΦ_aeval, hΦ_xM]
  · have heqM : (((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) * vM r) ^ d2 r +
        ∑ i : Fin (d2 r), Polynomial.aeval ((1 : M) ⊗ₜ[L] x₁⁻¹) (Q2M i) *
          (((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) * vM r) ^ i.1 = 0 := by
      apply hinjM
      rw [map_add, map_pow, map_sum, map_zero]
      have h1 : Algebra.TensorProduct.map M.val (AlgHom.id L F₁)
          (((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) * vM r) = x_Ω⁻¹ ^ m * v r := by
        rw [map_mul, hvM_eq r]
        congr 1
        have : Algebra.TensorProduct.map M.val (AlgHom.id L F₁) ((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) =
            ι_Ω (x₁⁻¹ ^ m) := rfl
        rw [this, map_pow, map_inv₀]
      rw [h1]
      have hsum_eq : ∑ i : Fin (d2 r),
          Algebra.TensorProduct.map M.val (AlgHom.id L F₁)
            (Polynomial.aeval ((1 : M) ⊗ₜ[L] x₁⁻¹) (Q2M i) *
              (((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) * vM r) ^ i.1) =
          ∑ i : Fin (d2 r), Polynomial.aeval x_Ω⁻¹ (Q2 r i) * (x_Ω⁻¹ ^ m * v r) ^ i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, h1, hmap_aeval, hQ2M i]
        congr 2
        have : Algebra.TensorProduct.map M.val (AlgHom.id L F₁) ((1 : M) ⊗ₜ[L] x₁⁻¹) =
            ι_Ω x₁⁻¹ := rfl
        rw [this, map_inv₀]
      rw [hsum_eq]; exact hQ2 r
    have heqF' := congrArg Φ heqM
    rw [map_add, map_pow, map_sum, map_zero] at heqF'
    have hΦ_inv : Φ ((1 : M) ⊗ₜ[L] x₁⁻¹) = (ι' x₁)⁻¹ := by rw [hΦa x₁⁻¹, map_inv₀]
    have hΦ_prod : Φ (((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) * vM r) = (ι' x₁)⁻¹ ^ m * Φ (vM r) := by
      rw [map_mul, hΦa, map_pow, map_inv₀]
    have hmemQ2 : ∀ i : Fin (d2 r),
        Polynomial.aeval (ι' x₁)⁻¹ ((Q2M i).map ψ) ∈ Algebra.adjoin L {(ι' x₁)⁻¹} := fun i ↦ by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨(Q2M i).map ψ, rfl⟩
    let polyF' : Polynomial (Algebra.adjoin L {(ι' x₁)⁻¹}) :=
      Polynomial.X ^ d2 r + ∑ i : Fin (d2 r),
        Polynomial.C (⟨Polynomial.aeval (ι' x₁)⁻¹ ((Q2M i).map ψ), hmemQ2 i⟩ :
          Algebra.adjoin L {(ι' x₁)⁻¹}) * Polynomial.X ^ i.1
    refine ⟨polyF', ?_, ?_⟩
    · refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (d2 r))).mpr fun i _ ↦ ?_
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 _) (WithBot.coe_lt_coe.mpr i.2)
    · rw [← Polynomial.aeval_def]
      have hev : Polynomial.aeval ((ι' x₁)⁻¹ ^ m * Φ (vM r)) polyF' =
          ((ι' x₁)⁻¹ ^ m * Φ (vM r)) ^ d2 r +
          ∑ i : Fin (d2 r), Polynomial.aeval (ι' x₁)⁻¹ ((Q2M i).map ψ) *
            ((ι' x₁)⁻¹ ^ m * Φ (vM r)) ^ i.1 := by
        simp only [polyF', map_add, map_pow, map_sum, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X]
        rfl
      rw [hev, ← hΦ_prod]
      refine (congrArg (Φ (((1 : M) ⊗ₜ[L] (x₁⁻¹ ^ m)) * vM r) ^ d2 r + ·)
        (Finset.sum_congr rfl fun i _ ↦ ?_)).trans heqF'
      rw [map_mul Φ (Polynomial.aeval _ _), map_pow Φ, hΦ_aeval, hΦ_inv]

/-- Genus invariance of the algebraic-closure base change `Ω ⊗[L] F₁`: if every finite
intermediate field `M / L` embeds `M ⊗[L] F₁` linearly disjointly into a genus-`g` function field
`F' / L` preserving the pole degree of `x₁`, then `genus Ω (Ω ⊗[L] F₁) = g`. -/
theorem genus_tensor_eq_of_finite_descent {L Ω F₁ : Type u} [Field L] [Field Ω] [Algebra L Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [Field F₁] [Algebra L F₁]
    (hF₁ : IsFunctionField L F₁) (hex₁ : IsIntegrallyClosedIn L F₁)
    {g : ℕ} (hg₁ : genus L F₁ = g)
    (hField : IsField (Ω ⊗[L] F₁))
    (hF_Ω : let _ : Field (Ω ⊗[L] F₁) := hField.toField; IsFunctionField Ω (Ω ⊗[L] F₁))
    {x₁ : F₁} (hx₁_tr : ¬ IsAlgebraic L x₁)
    (hdeg_poles_Ω : let _ : Field (Ω ⊗[L] F₁) := hField.toField
      let x_Ω : Ω ⊗[L] F₁ := (1 : Ω) ⊗ₜ[L] x₁
      (Divisor.poles hF_Ω (Units.mk0 x_Ω (by
        have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
        exact (map_ne_zero (Algebra.TensorProduct.includeRight (R := L) (A := Ω) (B := F₁))).mpr
          hx₁_ne))).degree =
        (Divisor.poles hF₁ (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))).degree)
    (hdesc : ∀ (M : IntermediateField L Ω) [FiniteDimensional L M],
      ∃ (F' : Type u) (_ : Field F') (_ : Algebra L F')
        (hF' : IsFunctionField L F') (_ : IsIntegrallyClosedIn L F')
        (ψ : M →+* L) (ι' : F₁ →+* F') (Φ : M ⊗[L] F₁ →+* F'),
        genus L F' = g ∧
        (∀ c : M, Φ (c ⊗ₜ[L] (1 : F₁)) = algebraMap L F' (ψ c)) ∧
        (∀ a : F₁, Φ ((1 : M) ⊗ₜ[L] a) = ι' a) ∧
        (Divisor.poles hF' (Units.mk0 (ι' x₁) ((map_ne_zero ι').mpr
          fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)))).degree =
          (Divisor.poles hF₁ (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))).degree ∧
        (∀ {k : ℕ} {v : Fin k → M ⊗[L] F₁},
          LinearIndependent M v → LinearIndependent L (fun r ↦ Φ (v r)))) :
    let _ : Field (Ω ⊗[L] F₁) := hField.toField
    genus Ω (Ω ⊗[L] F₁) = g := by
  classical
  let _ : Field (Ω ⊗[L] F₁) := hField.toField
  let ι_Ω : F₁ →+* (Ω ⊗[L] F₁) := Algebra.TensorProduct.includeRight.toRingHom
  have hι_Ω_alg : ∀ c : L, ι_Ω (algebraMap L F₁ c) = algebraMap Ω (Ω ⊗[L] F₁) (algebraMap L Ω c) :=
    fun c ↦ by
      change (1 : Ω) ⊗ₜ[L] (algebraMap L F₁ c) = (algebraMap L Ω c) ⊗ₜ[L] (1 : F₁)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let x_Ω : Ω ⊗[L] F₁ := (1 : Ω) ⊗ₜ[L] x₁
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
  have hx_Ω_ne : x_Ω ≠ 0 := (map_ne_zero ι_Ω).mpr hx₁_ne
  have hex_Ω : IsIntegrallyClosedIn Ω (Ω ⊗[L] F₁) := isIntegrallyClosedIn_of_isAlgClosed
  let m : ℕ := max (2 * g) (2 * genus Ω (Ω ⊗[L] F₁)) + 1
  let D₁ := m • Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)
  let D_Ω := m • Divisor.poles hF_Ω (Units.mk0 x_Ω hx_Ω_ne)
  have hdeg_pos : 1 ≤ (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := by
    rw [Divisor.degree_poles hF₁ (Units.mk0 x₁ hx₁_ne) hx₁_tr]
    have _ : FiniteDimensional L⟮x₁⟯ F₁ := hF₁.finiteDimensional_adjoin hx₁_tr
    exact_mod_cast Module.finrank_pos (R := L⟮x₁⟯) (M := F₁)
  obtain ⟨W₁, hW₁⟩ := exists_isRiemannRochDivisor hF₁ hex₁
  obtain ⟨W_Ω, hW_Ω⟩ := exists_isRiemannRochDivisor hF_Ω hex_Ω
  rw [hg₁] at hW₁
  have hdim₁ : (Divisor.dim D₁ : ℤ) = D₁.degree + 1 - (g : ℤ) := by
    have h := Divisor.isRiemannRochDivisor_iff.mp hW₁ D₁
    have hdeg_D1 : D₁.degree = (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := by
      change Divisor.degree (m • _) = _; rw [map_nsmul, nsmul_eq_mul]
    have hz : Divisor.dim (W₁ - D₁) = 0 :=
      dim_eq_zero_of_degree_lt_zero hF₁ (by
        rw [Divisor.degree_sub, hW₁.degree_eq hF₁ hex₁, hdeg_D1]
        have : (m : ℤ) ≤ (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree :=
          le_mul_of_one_le_right (Nat.cast_nonneg m) hdeg_pos
        omega)
    rw [hz] at h; omega
  have hdeg_DΩ : D_Ω.degree = D₁.degree := by
    change Divisor.degree (m • _) = Divisor.degree (m • _)
    rw [map_nsmul, map_nsmul, hdeg_poles_Ω]
  have hdim_Ω : (Divisor.dim D_Ω : ℤ) = D₁.degree + 1 - (genus Ω (Ω ⊗[L] F₁) : ℤ) := by
    have h := Divisor.isRiemannRochDivisor_iff.mp hW_Ω D_Ω
    have hdeg_D1 : D₁.degree = (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := by
      change Divisor.degree (m • _) = _; rw [map_nsmul, nsmul_eq_mul]
    have hz : Divisor.dim (W_Ω - D_Ω) = 0 :=
      dim_eq_zero_of_degree_lt_zero hF_Ω (by
        rw [Divisor.degree_sub, hW_Ω.degree_eq hF_Ω hex_Ω, hdeg_DΩ, hdeg_D1]
        have : (m : ℤ) ≤ (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree :=
          le_mul_of_one_le_right (Nat.cast_nonneg m) hdeg_pos
        omega)
    rw [hz, hdeg_DΩ] at h; omega
  have hle_g : genus Ω (Ω ⊗[L] F₁) ≤ g := by
    have _ : FiniteDimensional L ↥(riemannRochSpace D₁) := finiteDimensional_riemannRochSpace hF₁ D₁
    have _ : FiniteDimensional Ω ↥(riemannRochSpace D_Ω) :=
      finiteDimensional_riemannRochSpace hF_Ω D_Ω
    let bD₁ := Module.finBasis L ↥(riemannRochSpace D₁)
    have hli : LinearIndependent Ω (fun j ↦ ι_Ω (bD₁ j : F₁)) :=
      tensor_includeRight_linearDisjoint (Ω := Ω)
        (bD₁.linearIndependent.map' (riemannRochSpace D₁).subtype (Submodule.ker_subtype _))
    have hspan_le : Submodule.span Ω (Set.range fun j ↦ ι_Ω (bD₁ j : F₁)) ≤
        riemannRochSpace D_Ω := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      change ι_Ω (bD₁ j).1 ∈ riemannRochSpace (m • Divisor.poles hF_Ω (Units.mk0 x_Ω hx_Ω_ne))
      rw [mem_riemannRochSpace_nsmul_poles_iff hF_Ω hx_Ω_ne]
      have hj := (mem_riemannRochSpace_nsmul_poles_iff hF₁ hx₁_ne m (bD₁ j).1).mp (bD₁ j).2
      refine ⟨?_, ?_⟩
      · exact isIntegral_map_holomorphyRing_setOf_mem hF₁
          (R := Algebra.adjoin Ω {x_Ω}) (S := Ω ⊗[L] F₁)
          (ι_Ω.comp (holomorphyRing {P : Place L F₁ | x₁ ∈ P.integers}).val.toRingHom)
          (fun c ↦ by
            change _root_.IsIntegral (Algebra.adjoin Ω {x_Ω}) (ι_Ω (algebraMap L F₁ c))
            rw [hι_Ω_alg c]
            exact isIntegral_algebraMap
              (x := algebraMap Ω (Algebra.adjoin Ω {x_Ω}) (algebraMap L Ω c)))
          (by
            change _root_.IsIntegral (Algebra.adjoin Ω {x_Ω}) x_Ω
            exact isIntegral_algebraMap
              (x := (⟨x_Ω, Algebra.subset_adjoin (Set.mem_singleton x_Ω)⟩ :
                Algebra.adjoin Ω {x_Ω})))
          ⟨(bD₁ j).1, mem_holomorphyRing_iff.mpr ((mem_integralClosure_adjoin_iff hF₁).mp hj.1)⟩
      · have hinv := isIntegral_map_holomorphyRing_setOf_mem hF₁
          (R := Algebra.adjoin Ω {x_Ω⁻¹}) (S := Ω ⊗[L] F₁)
          (ι_Ω.comp (holomorphyRing {P : Place L F₁ | x₁⁻¹ ∈ P.integers}).val.toRingHom)
          (fun c ↦ by
            change _root_.IsIntegral (Algebra.adjoin Ω {x_Ω⁻¹}) (ι_Ω (algebraMap L F₁ c))
            rw [hι_Ω_alg c]
            exact isIntegral_algebraMap
              (x := algebraMap Ω (Algebra.adjoin Ω {x_Ω⁻¹}) (algebraMap L Ω c)))
          (by
            change _root_.IsIntegral (Algebra.adjoin Ω {x_Ω⁻¹}) (ι_Ω x₁⁻¹)
            rw [map_inv₀]
            exact isIntegral_algebraMap
              (x := (⟨x_Ω⁻¹, Algebra.subset_adjoin (Set.mem_singleton x_Ω⁻¹)⟩ :
                Algebra.adjoin Ω {x_Ω⁻¹})))
          ⟨x₁⁻¹ ^ m * (bD₁ j).1,
            mem_holomorphyRing_iff.mpr ((mem_integralClosure_adjoin_iff hF₁).mp hj.2)⟩
        change _root_.IsIntegral (Algebra.adjoin Ω {x_Ω⁻¹}) (ι_Ω (x₁⁻¹ ^ m * (bD₁ j).1)) at hinv
        rwa [map_mul, map_pow, map_inv₀] at hinv
    have hfr := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli, Fintype.card_fin, ← Divisor.dim_def, ← Divisor.dim_def] at hfr
    omega
  have hge_g : g ≤ genus Ω (Ω ⊗[L] F₁) := by
    have _ : FiniteDimensional Ω ↥(riemannRochSpace D_Ω) :=
      finiteDimensional_riemannRochSpace hF_Ω D_Ω
    let bDΩ := Module.finBasis Ω ↥(riemannRochSpace D_Ω)
    let NΩ := Module.finrank Ω ↥(riemannRochSpace D_Ω)
    obtain ⟨M, hfdM, vM, hvM_eq, hvM_mem⟩ := descend_poles_tuple_to_finite hField hx₁_ne m NΩ
      (fun r ↦ (bDΩ r : Ω ⊗[L] F₁))
      (fun r ↦ (mem_riemannRochSpace_nsmul_poles_iff hF_Ω hx_Ω_ne m (bDΩ r).1).mp (bDΩ r).2)
    have _ : FiniteDimensional L M := hfdM
    obtain ⟨F', _, _, hF', hex', ψ, ι', Φ, hg', hΦm, hΦa, hdeg', hΦdisj⟩ := hdesc M
    have hli_vM : LinearIndependent M vM := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmap := congrArg (Algebra.TensorProduct.map M.val (AlgHom.id L F₁)) hc
      rw [map_sum, map_zero] at hmap
      have hΩ : ∑ r : Fin NΩ, (c r : Ω) • (bDΩ r : Ω ⊗[L] F₁) = 0 := by
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hmap
        rw [← hvM_eq r, tensorMap_smul]
      have hliΩ := bDΩ.linearIndependent.map' (riemannRochSpace D_Ω).subtype
        (Submodule.ker_subtype _)
      intro r
      exact Subtype.ext (Fintype.linearIndependent_iff.mp hliΩ _ hΩ r)
    have hli_F' := hΦdisj hli_vM
    let D' := m • Divisor.poles hF' (Units.mk0 (ι' x₁) ((map_ne_zero ι').mpr hx₁_ne))
    have _ : FiniteDimensional L ↥(riemannRochSpace D') := finiteDimensional_riemannRochSpace hF' D'
    have hspan_le : Submodule.span L (Set.range fun r : Fin NΩ ↦ Φ (vM r)) ≤
        riemannRochSpace D' := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      exact hvM_mem hF' ψ ι' Φ hΦm hΦa r
    have hfr := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli_F', Fintype.card_fin, ← Divisor.dim_def] at hfr
    have hNΩ : NΩ = Divisor.dim D_Ω := (Divisor.dim_def D_Ω).symm
    have hdeg_D' : D'.degree = D₁.degree := by
      change Divisor.degree (m • _) = Divisor.degree (m • _)
      rw [map_nsmul, map_nsmul, hdeg']
    have hdeg_D1 : D₁.degree = (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := by
      change Divisor.degree (m • _) = _; rw [map_nsmul, nsmul_eq_mul]
    obtain ⟨W', hW'⟩ := exists_isRiemannRochDivisor hF' hex'
    rw [hg'] at hW'
    have hdim_D' : (Divisor.dim D' : ℤ) = D₁.degree + 1 - (g : ℤ) := by
      have h := Divisor.isRiemannRochDivisor_iff.mp hW' D'
      have hz : Divisor.dim (W' - D') = 0 :=
        dim_eq_zero_of_degree_lt_zero hF' (by
          rw [Divisor.degree_sub, hW'.degree_eq hF' hex', hdeg_D', hdeg_D1]
          have : (m : ℤ) ≤ (m : ℤ) * (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree :=
            le_mul_of_one_le_right (Nat.cast_nonneg m) hdeg_pos
          omega)
      rw [hz, hdeg_D'] at h; omega
    omega
  omega

end ChainClosureField

end AlgebraicGeometry
