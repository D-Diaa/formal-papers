module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign

import PaperLib.Algebra.Polynomial.IsometryCharpoly
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition

/-!
# Finite-Field Quadratic Level-Set Counting and Bereczky's Irreducible Isometry Theorem

This module develops exact quadratic level-set and $1$-subspace counting and Bereczky's
irreducible isometry theorem over arbitrary finite fields `K` (both characteristic `2` and odd
characteristic), building on `PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign`:

1. **Level-set and $1$-subspace counts**: exact formulas in all characteristics for
   `Nat.card {v : V // Q v = c}`, isotropic $1$-subspaces, nonsingular $1$-subspaces, and (in odd
   characteristic) square-value and nonsquare-value nonsingular $1$-subspaces, plus odd-dimensional
   isotropic vector counts.
2. **Bereczky's irreducible isometry theorem**: any quadratic space of dimension at least `2` with
   nondegenerate polar bilinear form admitting an irreducible isometry has even dimension and
   orthogonal sign `.minus`.

## Main declarations

- `QuadraticForm.natCard_preimage_ellipticPlane_anisotropicCoeff_zero`,
  `QuadraticForm.natCard_preimage_ellipticPlane_anisotropicCoeff_ne_zero`,
  `QuadraticForm.natCard_preimage_prod_hyperbolicPlane`,
  `QuadraticForm.natCard_preimage_zero_even_int`, `QuadraticForm.natCard_preimage_ne_zero_even_int`,
  `QuadraticForm.natCard_isotropic_line_mul_int`, `QuadraticForm.natCard_isotropic_line_int`,
  `QuadraticForm.natCard_nonsingular_line_int`, `QuadraticForm.natCard_square_nonsingular_line`,
  `QuadraticForm.natCard_nonsquare_nonsingular_line`, `QuadraticForm.natCard_preimage_zero_odd`.
- `QuadraticForm.even_finrank_and_orthogonalSign_eq_minus_of_irreducible`.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace QuadraticForm

/-! ### 1. Quadratic level-set counts and $1$-subspace counts -/

section LevelSetCounting

private lemma natCard_preimage_eq_of_equivalent {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (h : Q₁.Equivalent Q₂) (c : K) :
    Nat.card {v : V // Q₁ v = c} = Nat.card {w : W // Q₂ w = c} := by
  obtain ⟨e⟩ := h; exact Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, by simpa [e.map_app] using hv⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simpa [e.symm.map_app] using hw⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

private lemma natCard_ne_zero_eq_sub_one (K : Type*) [Field K] [Finite K] :
    Nat.card {x : K // x ≠ 0} = Nat.card K - 1 := by
  classical
  have heqK : K ≃ Unit ⊕ {x : K // x ≠ 0} :=
    { toFun := fun x ↦ if hx : x = 0 then Sum.inl () else Sum.inr ⟨x, hx⟩
      invFun := Sum.elim (fun _ ↦ 0) Subtype.val
      left_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx]
      right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨x, hx⟩ <;> simp [*] }
  have hsumK := Nat.card_congr heqK
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hsumK
  omega

private lemma irreducible_artinSchreierPoly (K : Type*) [Field K] [Finite K] :
    Irreducible
      (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (Aschbacher.anisotropicCoeff K)) := by
  let f : Polynomial K :=
    Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (Aschbacher.anisotropicCoeff K)
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hf_deg
  change Irreducible f
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hf_ne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf_deg]
  by_contra! hneither
  have hd_pos : ∀ p : Polynomial K, p ≠ 0 → ¬ IsUnit p → 1 ≤ p.natDegree := fun p hp0 hnp ↦
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
      exact hnp (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 ↦ hp0 (by simp [hc0])))
  have ha1 := hd_pos a ha0 hneither.1
  have hb1 := hd_pos b hb0 hneither.2
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one (by omega : a.natDegree = 1)
  apply Aschbacher.anisotropicCoeff_spec K r
  simpa [f] using show f.eval r = 0 by rw [hab, Polynomial.eval_mul, hr, zero_mul]

/-- Over any finite field `K`, `ellipticPlane K (Aschbacher.anisotropicCoeff K)` has `1` isotropic
vector (namely `0`). -/
theorem natCard_preimage_ellipticPlane_anisotropicCoeff_zero (K : Type*) [Field K] [Finite K] :
    Nat.card {v : Fin 2 → K //
      ellipticPlane K (Aschbacher.anisotropicCoeff K) v = 0} = 1 := by
  have heq : {v : Fin 2 → K // ellipticPlane K (Aschbacher.anisotropicCoeff K) v = 0} ≃
      {v : Fin 2 → K // v = 0} := Equiv.subtypeEquivRight fun v ↦
    ⟨fun h ↦ anisotropic_ellipticPlane_anisotropicCoeff K v h, fun h ↦ by simp [h]⟩
  let _ : Unique {v : Fin 2 → K // v = 0} := ⟨⟨0, rfl⟩, fun ⟨_, hv⟩ ↦ Subtype.ext hv⟩
  rw [Nat.card_congr heq, Nat.card_unique]

/-- Over any finite field `K` (of characteristic `2` or odd characteristic), each nonzero level set
of `ellipticPlane K (Aschbacher.anisotropicCoeff K)` has cardinality `Nat.card K + 1`. -/
theorem natCard_preimage_ellipticPlane_anisotropicCoeff_ne_zero (K : Type*) [Field K] [Finite K]
    {t : K} (ht : t ≠ 0) :
    Nat.card {v : Fin 2 → K // ellipticPlane K (Aschbacher.anisotropicCoeff K) v = t} =
      Nat.card K + 1 := by
  let c := Aschbacher.anisotropicCoeff K
  let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C c
  have hf_irr := irreducible_artinSchreierPoly K; have hf_ne : f ≠ 0 := hf_irr.ne_zero
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  let L := AdjoinRoot f; have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hdimL : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hf_ne).finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have : Finite L := Finite.of_equiv _ (Module.finBasis K L).equivFun.toEquiv.symm
  let α : L := AdjoinRoot.root f
  have hα_root : α ^ 2 - α + algebraMap K L c = 0 := by
    have hev := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at hev
    rwa [← AdjoinRoot.algebraMap_eq] at hev
  have h1α_root : f.eval₂ (algebraMap K L) (1 - α) = 0 := by
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]; linear_combination hα_root
  let σA : L →ₐ[K] L := AdjoinRoot.liftAlgHom f (Algebra.ofId K L) (1 - α) h1α_root
  let σ : L →+* L := σA.toRingHom
  have hσ_root : σ α = 1 - α := AdjoinRoot.liftAlgHom_root f (Algebra.ofId K L) (1 - α) h1α_root
  have hσK : ∀ k : K, σ (algebraMap K L k) = algebraMap K L k := σA.commutes
  have hσ_inv : Function.Involutive σ := fun x ↦
    AlgHom.congr_fun (AdjoinRoot.algHom_ext (g₁ := σA.comp σA) (g₂ := AlgHom.id K L) (by
      change σ (σ α) = α; rw [hσ_root, map_sub, map_one, hσ_root]; ring)) x
  have hσ_ne : σ ≠ RingHom.id L := fun heq ↦ by
    have hα_eq : 1 - α = α := by rw [← hσ_root, heq, RingHom.id_apply]
    have h2α : (2 : L) * α = 1 := by linear_combination -hα_eq
    by_cases h2 : (2 : K) = 0
    · have h2L : (2 : L) = 0 := by rw [← map_ofNat (algebraMap K L) 2, h2, map_zero]
      rw [h2L, zero_mul] at h2α; exact zero_ne_one h2α
    · have hαK : α = algebraMap K L (2 : K)⁻¹ := mul_left_cancel₀ (a := (2 : L))
        (by rw [← map_ofNat (algebraMap K L) 2, ← map_zero (algebraMap K L)]
            exact (algebraMap K L).injective.ne h2)
        (by rw [h2α, ← map_ofNat (algebraMap K L) 2, ← map_mul, mul_inv_cancel₀ h2, map_one])
      rw [hαK, ← map_pow, ← map_sub, ← map_add] at hα_root
      exact Aschbacher.anisotropicCoeff_spec K (2 : K)⁻¹
        ((algebraMap K L).injective (hα_root.trans (map_zero _).symm))
  have : FiniteField.IsQuadraticInvolution σ := ⟨hσ_inv, hσ_ne⟩
  let F := σ.eqLocusField (RingHom.id L)
  let toF : K →+* F :=
    { toFun := fun k ↦ ⟨algebraMap K L k, RingHom.mem_eqLocusField.mpr (hσK k)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hcard_F : Nat.card F = Nat.card K := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hdimL] at hsq
    nlinarith [Nat.card_pos (α := F), Nat.card_pos (α := K)]
  let _ := Fintype.ofFinite K; let _ := Fintype.ofFinite F
  let eF : K ≃+* F := RingEquiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
    ⟨fun _ _ hxy ↦ (algebraMap K L).injective (congrArg Subtype.val hxy),
      by simp only [← Nat.card_eq_fintype_card, hcard_F]⟩)
  let eL₀ : (Fin 2 → K) →ₗ[K] L :=
    { toFun := fun x ↦ x 0 • (1 : L) + x 1 • α
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun k x ↦ by simp only [Pi.smul_apply, smul_add, smul_smul]; rfl }
  have heL₀_inj : Function.Injective eL₀ := (injective_iff_map_eq_zero eL₀).mpr fun x hx ↦ by
    simp only [eL₀, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, mul_one] at hx
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 = 0 := (algebraMap K L).injective (by simpa [hx1, map_zero] using hx)
      ext i; fin_cases i <;> assumption
    · exfalso
      have hα_eq : α = algebraMap K L (-x 0 / x 1) := by
        apply mul_left_cancel₀ (a := algebraMap K L (x 1))
        · simpa using (algebraMap K L).injective.ne hx1
        · rw [← map_mul, mul_div_cancel₀ _ hx1, map_neg]; linear_combination hx
      rw [hα_eq, ← map_pow, ← map_sub, ← map_add] at hα_root
      exact Aschbacher.anisotropicCoeff_spec K (-x 0 / x 1)
        ((algebraMap K L).injective (hα_root.trans (map_zero _).symm))
  let eL : (Fin 2 → K) ≃ₗ[K] L :=
    LinearEquiv.ofBijective eL₀ ⟨heL₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hdimL])).mp heL₀_inj⟩
  have hnorm : ∀ x : Fin 2 → K, σ.relNorm hσ_inv (eL x) = eF (ellipticPlane K c x) := fun x ↦ by
    apply Subtype.ext; rw [RingHom.coe_relNorm_apply]
    change (x 0 • (1 : L) + x 1 • α) * σ (x 0 • (1 : L) + x 1 • α) =
      algebraMap K L (ellipticPlane K c x)
    simp only [Algebra.smul_def, mul_one, map_add, map_mul, hσK, hσ_root, ellipticPlane_apply,
      map_pow]
    linear_combination (algebraMap K L (x 1)) ^ 2 * (-hα_root)
  have hbij_fib : {v : Fin 2 → K // ellipticPlane K c v = t} ≃
      {u : L // σ.relNorm hσ_inv u = eF t} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨eL v, by rw [hnorm, hv]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨eL.symm u, eF.injective (by rw [← hnorm, eL.apply_symm_apply, hu])⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eL.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eL.apply_symm_apply _) }
  rw [Nat.card_congr hbij_fib, FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero
    (σ := σ) (by simpa using eF.map_ne_zero_iff.mpr ht), hcard_F]

/-- Level-set recurrence when taking an orthogonal product with `hyperbolicPlane K`:
`Nat.card {p // (Q₀.prod (hyperbolicPlane K)) p = c} = q * N(Q₀, c) + (q - 1) * |V₀|`. -/
theorem natCard_preimage_prod_hyperbolicPlane {K V₀ : Type*} [Field K] [Finite K]
    [AddCommGroup V₀] [Module K V₀] [Finite V₀] (Q₀ : QuadraticForm K V₀) (c : K) :
    Nat.card {p : V₀ × (Fin 2 → K) // (Q₀.prod (hyperbolicPlane K)) p = c} =
      Nat.card K * Nat.card {u : V₀ // Q₀ u = c} + (Nat.card K - 1) * Nat.card V₀ := by
  classical
  let S := {p : V₀ × (Fin 2 → K) // (Q₀.prod (hyperbolicPlane K)) p = c}
  let A := {p : V₀ × (Fin 2 → K) // (Q₀.prod (hyperbolicPlane K)) p = c ∧ p.2 0 = 0}
  let B := {p : V₀ × (Fin 2 → K) // (Q₀.prod (hyperbolicPlane K)) p = c ∧ p.2 0 ≠ 0}
  have heq_sum : S ≃ A ⊕ B :=
    { toFun := fun p ↦ if hp : p.1.2 0 = 0 then Sum.inl ⟨p.1, p.2, hp⟩
        else Sum.inr ⟨p.1, p.2, hp⟩
      invFun := Sum.elim (fun p ↦ ⟨p.1, p.2.1⟩) (fun p ↦ ⟨p.1, p.2.1⟩)
      left_inv := fun p ↦ by by_cases hp : p.1.2 0 = 0 <;> simp [hp]
      right_inv := fun x ↦ by rcases x with ⟨p, _, h0⟩ | ⟨p, _, hne⟩ <;> simp [*] }
  have heqA : A ≃ K × {u : V₀ // Q₀ u = c} :=
    { toFun := fun p ↦ (p.1.2 1, ⟨p.1.1,
        by simpa [QuadraticMap.prod_apply, hyperbolicPlane_apply, p.2.2] using p.2.1⟩)
      invFun := fun ⟨y, u, hu⟩ ↦ ⟨(u, ![0, y]), by
        simp [QuadraticMap.prod_apply, hyperbolicPlane_apply, hu], rfl⟩
      left_inv := fun ⟨⟨u, x⟩, _, hx0⟩ ↦
        Subtype.ext (Prod.ext rfl (by ext i; fin_cases i <;> [exact hx0.symm; rfl]))
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have heqB : B ≃ {x : K // x ≠ 0} × V₀ :=
    { toFun := fun p ↦ (⟨p.1.2 0, p.2.2⟩, p.1.1)
      invFun := fun ⟨⟨x, hx⟩, u⟩ ↦ ⟨(u, ![x, (c - Q₀ u) / x]), by
        simp only [QuadraticMap.prod_apply, hyperbolicPlane_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [mul_div_cancel₀ _ hx, add_sub_cancel], by simp [hx]⟩
      left_inv := fun ⟨⟨u, x⟩, hp, hx0⟩ ↦ Subtype.ext (Prod.ext rfl (by
        ext i; fin_cases i
        · rfl
        · simp only [QuadraticMap.prod_apply, hyperbolicPlane_apply] at hp
          change (c - Q₀ u) / x 0 = x 1; exact (div_eq_iff hx0).mpr (by linear_combination -hp)))
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq_sum, Nat.card_sum, Nat.card_congr heqA, Nat.card_congr heqB,
    Nat.card_prod, Nat.card_prod, natCard_ne_zero_eq_sub_one K]

private lemma natCard_preimage_base_hyperbolicPlane (K : Type*) [Field K] [Finite K] (c : K) :
    (Nat.card {v : Fin 2 → K // hyperbolicPlane K v = c} : ℤ) =
      @ite _ (c = 0) (Classical.propDecidable _)
        (2 * (Nat.card K : ℤ) - 1) ((Nat.card K : ℤ) - 1) := by
  have heq : {v : Fin 2 → K // hyperbolicPlane K v = c} ≃
      {p : Unit × (Fin 2 → K) // ((0 : QuadraticForm K Unit).prod (hyperbolicPlane K)) p = c} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨((), v), by simpa using hv⟩
      invFun := fun ⟨⟨_, v⟩, hv⟩ ↦ ⟨v, by simpa using hv⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨⟨⟩, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr heq, natCard_preimage_prod_hyperbolicPlane (0 : QuadraticForm K Unit) c,
    Nat.card_unique (α := Unit), mul_one]
  have hq : 1 ≤ Nat.card K := Nat.card_pos
  by_cases hc : c = 0
  · subst hc; let _ : Unique {u : Unit // (0 : QuadraticForm K Unit) u = 0} :=
      { default := ⟨(), rfl⟩, uniq := fun ⟨⟨⟩, _⟩ ↦ rfl }
    rw [Nat.card_unique (α := {u : Unit // (0 : QuadraticForm K Unit) u = 0}), mul_one,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd rfl h]; omega
  · have hc0 : IsEmpty {u : Unit // (0 : QuadraticForm K Unit) u = c} :=
      ⟨fun ⟨_, hu⟩ ↦ hc (by simpa using hu.symm)⟩
    rw [@Nat.card_of_isEmpty _ hc0, mul_zero, zero_add,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hc]; omega

private lemma prod_hyperbolicPi_succ_equivalent {K V₀ : Type*} [CommRing K]
    [AddCommGroup V₀] [Module K V₀] (Q₀ : QuadraticForm K V₀) (k : ℕ) :
    (Q₀.prod (hyperbolicPi K (k + 1))).Equivalent
      ((Q₀.prod (hyperbolicPi K k)).prod (hyperbolicPlane K)) :=
  ⟨((QuadraticMap.IsometryEquiv.prodAssoc Q₀ (hyperbolicPi K k) (hyperbolicPlane K)).trans
    ((QuadraticMap.IsometryEquiv.refl Q₀).prod
      ((QuadraticMap.IsometryEquiv.prodComm (hyperbolicPi K k) (hyperbolicPlane K)).trans
        (by rw [hyperbolicPi_def K k, hyperbolicPi_def K (k + 1)]
            exact QuadraticMap.IsometryEquiv.consPi fun _ ↦ hyperbolicPlane K)))).symm⟩

private lemma natCard_preimage_prod_hyperbolicPi_even_int {K V₀ : Type*} [Field K] [Finite K]
    [AddCommGroup V₀] [Module K V₀] [Finite V₀] (Q₀ : QuadraticForm K V₀)
    (hV₀ : Nat.card V₀ = Nat.card K ^ 2) (s : ℤ)
    (h0 : (Nat.card {v : V₀ // Q₀ v = 0} : ℤ) = (Nat.card K : ℤ) + s * ((Nat.card K : ℤ) - 1))
    (hc : ∀ c : K, c ≠ 0 → (Nat.card {v : V₀ // Q₀ v = c} : ℤ) = (Nat.card K : ℤ) - s)
    (k : ℕ) :
    (Nat.card {p : V₀ × (Fin k → Fin 2 → K) // (Q₀.prod (hyperbolicPi K k)) p = 0} : ℤ) =
        (Nat.card K : ℤ) ^ (2 * (k + 1) - 1) +
          s * ((Nat.card K : ℤ) - 1) * (Nat.card K : ℤ) ^ k ∧
      ∀ c : K, c ≠ 0 →
        (Nat.card {p : V₀ × (Fin k → Fin 2 → K) // (Q₀.prod (hyperbolicPi K k)) p = c} : ℤ) =
          (Nat.card K : ℤ) ^ (2 * (k + 1) - 1) - s * (Nat.card K : ℤ) ^ k := by
  have hq1 : 1 ≤ Nat.card K := Nat.card_pos
  induction k with
  | zero =>
    let L : (V₀ × (Fin 0 → Fin 2 → K)) ≃ₗ[K] V₀ :=
      { toFun := Prod.fst, invFun := fun v ↦ (v, 0), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl,
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }
    have heqv : (Q₀.prod (hyperbolicPi K 0)).Equivalent Q₀ :=
      ⟨{ toLinearEquiv := L, map_app' := fun p ↦ by simp [hyperbolicPi_apply, L] }⟩
    exact ⟨by rw [natCard_preimage_eq_of_equivalent heqv 0, h0]; simp,
      fun c hc0 ↦ by rw [natCard_preimage_eq_of_equivalent heqv c, hc c hc0]; simp⟩
  | succ k ih =>
    have hcard_prod : Nat.card (V₀ × (Fin k → Fin 2 → K)) = Nat.card K ^ (2 * k + 2) := by
      rw [Nat.card_prod, hV₀, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]; ring
    have he := prod_hyperbolicPi_succ_equivalent Q₀ k
    refine ⟨?_, fun c hc0 ↦ ?_⟩
    · rw [natCard_preimage_eq_of_equivalent he 0, natCard_preimage_prod_hyperbolicPlane,
        hcard_prod]; push_cast [hq1]
      rw [ih.1, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega]; ring
    · rw [natCard_preimage_eq_of_equivalent he c, natCard_preimage_prod_hyperbolicPlane,
        hcard_prod]; push_cast [hq1]
      rw [ih.2 c hc0, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega]; ring

private lemma polarBilin_prod_nondegenerate {K V₁ V₂ : Type*} [CommRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {Q₁ : QuadraticForm K V₁} {Q₂ : QuadraticForm K V₂}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate) :
    (Q₁.prod Q₂).polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin (Q₁.prod Q₂)).isRefl).mpr fun x hx ↦
    Prod.ext (h₁.1 x.1 fun y₁ ↦ by simpa [QuadraticMap.polar_prod] using hx (y₁, 0))
      (h₂.1 x.2 fun y₂ ↦ by simpa [QuadraticMap.polar_prod] using hx (0, y₂))

private lemma polarBilin_nondegenerate_of_equivalent {K V W : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W}
    (h₁ : Q₁.polarBilin.Nondegenerate) (heqv : Q₁.Equivalent Q₂) :
    Q₂.polarBilin.Nondegenerate := by
  obtain ⟨e⟩ := heqv; refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (QuadraticMap.isSymm_polarBilin Q₂).isRefl).mpr fun x hx ↦ ?_
  have hs : e.symm x = 0 := h₁.1 (e.symm x) fun y ↦ by
    have hxy := hx (e y); rw [QuadraticMap.polarBilin_apply_apply] at hxy ⊢
    rwa [QuadraticMap.polar, ← e.map_app (e.symm x + y), ← e.map_app (e.symm x), ← e.map_app y,
      map_add, e.apply_symm_apply]
  simpa using congrArg e hs

private lemma natCard_preimage_even_aux {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    (Nat.card {v : V // Q v = 0} : ℤ) = (Nat.card K : ℤ) ^ (2 * m - 1) +
        Q.orthogonalSign.intVal * ((Nat.card K : ℤ) - 1) * (Nat.card K : ℤ) ^ (m - 1) ∧
      ∀ c : K, c ≠ 0 →
        (Nat.card {v : V // Q v = c} : ℤ) = (Nat.card K : ℤ) ^ (2 * m - 1) -
          Q.orthogonalSign.intVal * (Nat.card K : ℤ) ^ (m - 1) := by
  have hevenV : Even (Module.finrank K V) := ⟨m, by omega⟩
  have hV₀ : Nat.card (Fin 2 → K) = Nat.card K ^ 2 := by simp [Nat.card_fun]
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  by_cases hs : Q.orthogonalSign = .plus
  · have heqv : Q.Equivalent (hyperbolicPi K (k + 1)) := by
      have h := (orthogonalSign_eq_plus_iff_of_even hevenV).mp hs
      rwa [hdim, Nat.mul_div_right (k + 1) (by decide)] at h
    have heqv_prod : (hyperbolicPi K (k + 1)).Equivalent
        ((hyperbolicPlane K).prod (hyperbolicPi K k)) := by
      rw [hyperbolicPi_def K (k + 1), hyperbolicPi_def K k]
      exact ⟨(QuadraticMap.IsometryEquiv.consPi fun _ ↦ hyperbolicPlane K).symm⟩
    have hbase := natCard_preimage_prod_hyperbolicPi_even_int (hyperbolicPlane K) hV₀ 1
      (by rw [natCard_preimage_base_hyperbolicPlane K 0]; simp; ring)
      (fun c hc ↦ by rw [natCard_preimage_base_hyperbolicPlane K c]; simp [hc]) k
    rw [hs, Aschbacher.OrthogonalSign.intVal_plus]
    exact ⟨by rw [natCard_preimage_eq_of_equivalent (heqv.trans heqv_prod) 0, hbase.1]; simp,
      fun c hc ↦ by
        rw [natCard_preimage_eq_of_equivalent (heqv.trans heqv_prod) c, hbase.2 c hc]; simp⟩
  · have hsign : Q.orthogonalSign = .minus := by
      have hz : Q.orthogonalSign ≠ .zero := by
        rw [ne_eq, orthogonalSign_eq_zero_iff]; exact Nat.not_odd_iff_even.mpr hevenV
      cases hs' : Q.orthogonalSign <;> simp_all
    let E := ellipticPlane K (Aschbacher.anisotropicCoeff K)
    have hEprod_sign : orthogonalSign (E.prod (hyperbolicPi K k)) = .minus := by
      rw [orthogonalSign_prod (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate K)
        (polarBilin_hyperbolicPi_nondegenerate K k) (Or.inl ⟨1, by simp⟩)]; simp
    have heqv : Q.Equivalent (E.prod (hyperbolicPi K k)) := by
      rw [equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite hevenV
        ⟨k + 1, by simp [Module.finrank_prod, Module.finrank_pi_fintype]; ring⟩ hQ
        (polarBilin_prod_nondegenerate (polarBilin_ellipticPlane_anisotropicCoeff_nondegenerate K)
          (polarBilin_hyperbolicPi_nondegenerate K k))]
      exact ⟨by simp [Module.finrank_prod, Module.finrank_pi_fintype]; omega,
        hsign.trans hEprod_sign.symm⟩
    have hbase := natCard_preimage_prod_hyperbolicPi_even_int E hV₀ (-1)
      (by rw [natCard_preimage_ellipticPlane_anisotropicCoeff_zero]; push_cast; ring)
      (fun c hc ↦ by
        rw [natCard_preimage_ellipticPlane_anisotropicCoeff_ne_zero K hc]; push_cast; ring) k
    rw [hsign, Aschbacher.OrthogonalSign.intVal_minus]
    exact ⟨by rw [natCard_preimage_eq_of_equivalent heqv 0, hbase.1]; simp,
      fun c hc ↦ by rw [natCard_preimage_eq_of_equivalent heqv c, hbase.2 c hc]; simp⟩

/-- Exact count of isotropic vectors in an even-dimensional (`2 * m`, `1 ≤ m`) polar-nondegenerate
quadratic space over any finite field `K`:
`N(Q, 0) = q ^ (2 * m - 1) + Q.orthogonalSign.intVal * (q - 1) * q ^ (m - 1)`. -/
theorem natCard_preimage_zero_even_int {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    (Nat.card {v : V // Q v = 0} : ℤ) = (Nat.card K : ℤ) ^ (2 * m - 1) +
      Q.orthogonalSign.intVal * (Nat.card K - 1) * (Nat.card K : ℤ) ^ (m - 1) :=
  (natCard_preimage_even_aux hQ hm hdim).1

/-- Exact count of vectors of value `c ≠ 0` in an even-dimensional (`2 * m`, `1 ≤ m`)
polar-nondegenerate quadratic space over any finite field `K`:
`N(Q, c) = q ^ (2 * m - 1) - Q.orthogonalSign.intVal * q ^ (m - 1)`. -/
theorem natCard_preimage_ne_zero_even_int {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) {c : K} (hc : c ≠ 0) :
    (Nat.card {v : V // Q v = c} : ℤ) = (Nat.card K : ℤ) ^ (2 * m - 1) -
      Q.orthogonalSign.intVal * (Nat.card K : ℤ) ^ (m - 1) :=
  (natCard_preimage_even_aux hQ hm hdim).2 c hc

private lemma span_singleton_eq_of_finrank_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {L : Submodule K V} (hL : Module.finrank K L = 1) {v : L} (hv : v ≠ 0) :
    Submodule.span K {(v : V)} = L := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
    (by rw [finrank_span_singleton fun h0 ↦ hv (Subtype.ext h0), hL])

private lemma natCard_fiber_line_map {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (P : Submodule K V → Prop) :
    (Nat.card K - 1) * Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ P L} =
      Nat.card {v : V // v ≠ 0 ∧ P (Submodule.span K {v})} := by
  let Lines := {L : Submodule K V // Module.finrank K L = 1 ∧ P L}
  let Vecs := {v : V // v ≠ 0 ∧ P (Submodule.span K {v})}
  let proj : Vecs → Lines := fun v ↦ ⟨Submodule.span K {v.1}, finrank_span_singleton v.2.1, v.2.2⟩
  have hfib : ∀ L : Lines, {v : Vecs // proj v = L} ≃ {u : L.1 // u ≠ 0} := fun L ↦
    { toFun := fun ⟨⟨v, hv0, _⟩, hvL⟩ ↦ ⟨⟨v, by
        have hsp := congrArg Subtype.val hvL; dsimp [proj] at hsp
        rw [← hsp]; exact Submodule.subset_span (Set.mem_singleton v)⟩,
        fun hu ↦ hv0 (congrArg Subtype.val hu)⟩
      invFun := fun ⟨u, hu0⟩ ↦
        have hsp := span_singleton_eq_of_finrank_one L.2.1 hu0
        ⟨⟨u, fun h0 ↦ hu0 (Subtype.ext h0), by rw [hsp]; exact L.2.2⟩, Subtype.ext hsp⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hcard_L : ∀ L : Lines, Nat.card {u : L.1 // u ≠ 0} = Nat.card K - 1 := fun L ↦ by
    have : FiniteDimensional K L.1 := Module.finite_of_finrank_pos (by rw [L.2.1]; decide)
    let heq := (Module.finBasisOfFinrankEq K L.1 L.2.1).equivFun.toEquiv.trans
      (Equiv.funUnique (Fin 1) K)
    rw [Nat.card_congr (
      { toFun := fun ⟨u, hu⟩ ↦ ⟨heq u, fun h0 ↦ hu (heq.injective (by simpa [heq] using h0))⟩
        invFun := fun ⟨k, hk⟩ ↦
          ⟨heq.symm k, fun h0 ↦ hk (heq.symm.injective (by simpa [heq] using h0))⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (heq.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (heq.apply_symm_apply _) } :
        {u : L.1 // u ≠ 0} ≃ {k : K // k ≠ 0}), natCard_ne_zero_eq_sub_one K]
  have : Finite V := Finite.of_equiv _ (Module.finBasis K V).equivFun.toEquiv.symm
  have : Finite (Submodule K V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ := Fintype.ofFinite Lines
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_sigma,
    Finset.sum_congr rfl (fun L _ ↦ (Nat.card_congr (hfib L)).trans (hcard_L L)),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]

/-- Exact product formula for the number of isotropic $1$-subspaces in an even-dimensional (`2 * m`,
`1 ≤ m`) polar-nondegenerate quadratic space:
`(q - 1) * card = (q ^ m - σ) * (q ^ (m - 1) + σ)`. -/
theorem natCard_isotropic_line_mul_int {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    ((Nat.card K : ℤ) - 1) *
        (Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ∀ v ∈ L, Q v = 0} : ℤ) =
      ((Nat.card K : ℤ) ^ m - Q.orthogonalSign.intVal) *
        ((Nat.card K : ℤ) ^ (m - 1) + Q.orthogonalSign.intVal) := by
  classical
  have : Finite V := Finite.of_equiv _ (Module.finBasis K V).equivFun.toEquiv.symm
  have hline := natCard_fiber_line_map (K := K) (V := V) (fun L ↦ ∀ v ∈ L, Q v = 0)
  have hiff : ∀ v : V, (∀ w ∈ Submodule.span K {v}, Q w = 0) ↔ Q v = 0 := fun v ↦
    ⟨fun h ↦ h v (Submodule.subset_span (Set.mem_singleton v)), fun hv w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; simp [Q.map_smul, hv]⟩
  have hsum := Nat.card_congr ({
    toFun := fun ⟨v, hv⟩ ↦ if h0 : v = 0 then Sum.inl () else Sum.inr ⟨v, h0, hv⟩
    invFun := Sum.elim (fun _ ↦ ⟨0, map_zero Q⟩) (fun ⟨v, _, hv⟩ ↦ ⟨v, hv⟩)
    left_inv := fun ⟨v, _⟩ ↦ by by_cases h0 : v = 0 <;> simp [h0]
    right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨_, h0, _⟩ <;> simp [*] } :
    {v : V // Q v = 0} ≃ Unit ⊕ {v : V // v ≠ 0 ∧ Q v = 0})
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hsum
  have hmul : (Nat.card K - 1) * Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧
      ∀ v ∈ L, Q v = 0} = Nat.card {v : V // Q v = 0} - 1 := by
    rw [hline, Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ and_congr_right fun _ ↦ hiff v)]
    omega
  have hq1 : 1 ≤ Nat.card K := Nat.card_pos; have h1 : 1 ≤ Nat.card {v : V // Q v = 0} := by omega
  have hmul_int := congrArg (Nat.cast (R := ℤ)) hmul; push_cast [hq1, h1] at hmul_int
  rw [hmul_int, natCard_preimage_zero_even_int hQ hm hdim]
  have hsq : Q.orthogonalSign.intVal ^ 2 = 1 := by
    have hz : Q.orthogonalSign ≠ .zero := by
      rw [ne_eq, orthogonalSign_eq_zero_iff]; exact Nat.not_odd_iff_even.mpr ⟨m, by omega⟩
    cases hs : Q.orthogonalSign <;> simp_all
  have hpow : (Nat.card K : ℤ) ^ (2 * m - 1) =
      (Nat.card K : ℤ) ^ m * (Nat.card K : ℤ) ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hqm : (Nat.card K : ℤ) ^ m = (Nat.card K : ℤ) * (Nat.card K : ℤ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [hpow, hqm]; linear_combination hsq

/-- Exact count of isotropic $1$-subspaces in an even-dimensional (`2 * m`, `1 ≤ m`)
polar-nondegenerate quadratic space over any finite field `K`. -/
theorem natCard_isotropic_line_int {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    (Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ∀ v ∈ L, Q v = 0} : ℤ) =
      (((Nat.card K : ℤ) ^ m - Q.orthogonalSign.intVal) *
        ((Nat.card K : ℤ) ^ (m - 1) + Q.orthogonalSign.intVal)) / ((Nat.card K : ℤ) - 1) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  exact (Int.ediv_eq_of_eq_mul_right (by omega)
    (natCard_isotropic_line_mul_int hQ hm hdim).symm).symm

/-- Exact count of nonsingular $1$-subspaces in an even-dimensional (`2 * m`, `1 ≤ m`)
polar-nondegenerate quadratic space over any finite field `K`:
`q ^ (m - 1) * (q ^ m - Q.orthogonalSign.intVal)`. -/
theorem natCard_nonsingular_line_int {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    (Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} : ℤ) =
      (Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) ^ m - Q.orthogonalSign.intVal) := by
  classical
  have : Finite V := Finite.of_equiv _ (Module.finBasis K V).equivFun.toEquiv.symm
  have hline := natCard_fiber_line_map (K := K) (V := V) (fun L ↦ ¬ ∀ v ∈ L, Q v = 0)
  have hiff : ∀ v : V, (¬ ∀ w ∈ Submodule.span K {v}, Q w = 0) ↔ Q v ≠ 0 := fun v ↦ by
    rw [not_iff_not]; exact ⟨fun h ↦ h v (Submodule.subset_span (Set.mem_singleton v)),
      fun hv w hw ↦ by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; simp [Q.map_smul, hv]⟩
  have heqv_v : {v : V // v ≠ 0 ∧ ¬ ∀ w ∈ Submodule.span K {v}, Q w = 0} ≃ {v : V // Q v ≠ 0} :=
    { toFun := fun ⟨v, _, hv⟩ ↦ ⟨v, (hiff v).mp hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, fun h0 ↦ hv (by simp [h0]), (hiff v).mpr hv⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have htot := Nat.card_congr (
    { toFun := fun v ↦ if hv : Q v = 0 then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : Q v = 0 <;> simp [hv]
      right_inv := fun x ↦ by rcases x with ⟨_, hv⟩ | ⟨_, hv⟩ <;> simp [hv] } :
    V ≃ {v : V // Q v = 0} ⊕ {v : V // Q v ≠ 0})
  rw [Nat.card_sum, Module.natCard_eq_pow_finrank (K := K) (V := V), hdim] at htot
  have hmul : (Nat.card K - 1) *
      Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} +
      Nat.card {v : V // Q v = 0} = Nat.card K ^ (2 * m) := by
    rw [hline, Nat.card_congr heqv_v, add_comm]; exact htot.symm
  have hq1 : 1 ≤ Nat.card K := Nat.card_pos
  have hcast := congrArg (Nat.cast (R := ℤ)) hmul; push_cast [hq1] at hcast
  have hmul_int : ((Nat.card K : ℤ) - 1) *
      (Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} : ℤ) =
      ((Nat.card K : ℤ) - 1) *
        ((Nat.card K : ℤ) ^ (m - 1) * ((Nat.card K : ℤ) ^ m - Q.orthogonalSign.intVal)) := by
    rw [show ((Nat.card K : ℤ) - 1) * (Nat.card {L : Submodule K V //
        Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} : ℤ) = (Nat.card K : ℤ) ^ (2 * m) -
        (Nat.card {v : V // Q v = 0} : ℤ) by linear_combination hcast,
      natCard_preimage_zero_even_int hQ hm hdim,
      show (Nat.card K : ℤ) ^ (2 * m) = (Nat.card K : ℤ) * ((Nat.card K : ℤ) ^ m *
        (Nat.card K : ℤ) ^ (m - 1)) by rw [← pow_add, ← pow_succ']; congr 1; omega,
      show (Nat.card K : ℤ) ^ (2 * m - 1) = (Nat.card K : ℤ) ^ m * (Nat.card K : ℤ) ^ (m - 1) by
        rw [← pow_add]; congr 1; omega]; ring
  have hq : 1 < Nat.card K := Finite.one_lt_card
  exact mul_left_cancel₀ (show (Nat.card K : ℤ) - 1 ≠ 0 by omega) hmul_int

/-- Over any finite field `K` of odd characteristic (`Invertible (2 : K)`), the number of
square-value nonsingular $1$-subspaces equals half the total number of nonsingular $1$-subspaces.
-/
theorem natCard_square_nonsingular_line {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    2 * Nat.card {L : Submodule K V //
        Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)} =
      Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} := by
  let Lines := {L : Submodule K V //
    Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)}
  let Vecs := {v : V // Q v = 1}
  let proj : Vecs → Lines := fun ⟨v, hv⟩ ↦
    ⟨Submodule.span K {v}, finrank_span_singleton (fun h0 ↦ one_ne_zero (by
        rw [h0, map_zero] at hv; exact hv.symm)),
      ⟨v, Submodule.subset_span (Set.mem_singleton v), by simp [hv]⟩⟩
  have hcard_fib : ∀ L : Lines, Nat.card {v : Vecs // proj v = L} = 2 := fun L ↦ by
    obtain ⟨w₀, hw₀L, hw₀_ne, c, hc⟩ := L.2.2
    have hc0 : c ≠ 0 := fun hc0 ↦ hw₀_ne (by simp [hc, hc0])
    let v₀ : V := c⁻¹ • w₀
    have hQv₀ : Q v₀ = 1 := by rw [Q.map_smul, smul_eq_mul, hc]; field_simp
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0, map_zero] at hQv₀; exact hQv₀.symm)
    have hsp := span_singleton_eq_of_finrank_one L.2.1 (fun h0 ↦ hv₀_ne (congrArg Subtype.val h0) :
      (⟨v₀, L.1.smul_mem _ hw₀L⟩ : L.1) ≠ 0)
    have h2 : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
    have hneg : (-1 : K) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
    have hv_pm : ∀ v : Vecs, proj v = L → v.1 = v₀ ∨ v.1 = -v₀ := fun ⟨v, hv⟩ hvL ↦ by
      have hv_mem : v ∈ L.1 := by
        have hsp' := congrArg Subtype.val hvL; dsimp [proj] at hsp'
        rw [← hsp']; exact Submodule.subset_span (Set.mem_singleton v)
      rw [← hsp] at hv_mem; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv_mem
      rw [Q.map_smul, smul_eq_mul, hQv₀, mul_one] at hv
      exact (mul_self_eq_one_iff.mp hv).elim (fun h ↦ Or.inl (by simp [h]))
        (fun h ↦ Or.inr (by simp [h]))
    classical
    have heqv : {v : Vecs // proj v = L} ≃ Bool :=
      { toFun := fun v ↦ decide (v.1.1 = v₀)
        invFun := fun b ↦ cond b ⟨⟨v₀, hQv₀⟩, Subtype.ext hsp⟩
          ⟨⟨-v₀, by simp [hQv₀]⟩, Subtype.ext (by
            dsimp only [proj]; rw [← hsp]
            change Submodule.span K {(-v₀ : V)} = Submodule.span K {(v₀ : V)}
            rw [← Set.neg_singleton, Submodule.span_neg])⟩
        left_inv := fun v ↦ by
          dsimp only; rcases hv_pm v.1 v.2 with hpos | hneg'
          · rw [decide_eq_true hpos, Bool.cond_true]; exact Subtype.ext (Subtype.ext hpos.symm)
          · have hne' : v.1.1 ≠ v₀ := fun h ↦ hneg (smul_left_injective K hv₀_ne
              (by simpa [neg_one_smul, one_smul] using hneg'.symm.trans h))
            rw [decide_eq_false hne', Bool.cond_false]; exact Subtype.ext (Subtype.ext hneg'.symm)
        right_inv := fun b ↦ by
          cases b
          · simp only [Bool.cond_false, decide_eq_false_iff_not]; exact fun heq ↦
              hneg (smul_left_injective K hv₀_ne (by simpa [neg_one_smul, one_smul] using heq))
          · simp }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have : Finite V := Finite.of_equiv _ (Module.finBasis K V).equivFun.toEquiv.symm
  have : Finite (Submodule K V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ := Fintype.ofFinite Lines
  have hcard_vecs : Nat.card Vecs = 2 * Nat.card Lines := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv proj).symm, Nat.card_sigma,
      Finset.sum_congr rfl (fun L _ ↦ hcard_fib L), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  have h1 : (Nat.card Vecs : ℤ) =
      (Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} : ℤ) := by
    rw [natCard_preimage_ne_zero_even_int hQ hm hdim one_ne_zero,
      natCard_nonsingular_line_int hQ hm hdim,
      show (Nat.card K : ℤ) ^ (2 * m - 1) = (Nat.card K : ℤ) ^ (m - 1) * (Nat.card K : ℤ) ^ m by
        rw [← pow_add]; congr 1; omega]; ring
  have h1' := Int.ofNat.inj h1; dsimp only [Lines] at hcard_vecs; omega

/-- Over any finite field `K` of odd characteristic (`Invertible (2 : K)`), the number of
nonsquare-value nonsingular $1$-subspaces equals half the total number of nonsingular $1$-subspaces.
-/
theorem natCard_nonsquare_nonsingular_line {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hdim : Module.finrank K V = 2 * m) :
    2 * Nat.card {L : Submodule K V //
        Module.finrank K L = 1 ∧ ∃ w ∈ L, ¬ IsSquare (Q w)} =
      Nat.card {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} := by
  have : Finite V := Finite.of_equiv _ (Module.finBasis K V).equivFun.toEquiv.symm
  have : Finite (Submodule K V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have hdisj : ∀ L : Submodule K V, Module.finrank K L = 1 →
      ((∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)) ↔
        (¬ ∀ v ∈ L, Q v = 0) ∧ ¬ (∃ w ∈ L, ¬ IsSquare (Q w))) := fun L hL ↦ by
    refine ⟨fun ⟨w, hwL, hw_ne, hsq⟩ ↦ ⟨fun hall ↦ hw_ne (hall w hwL), ?_⟩, ?_⟩
    · rintro ⟨u, huL, husq⟩
      have hsp := span_singleton_eq_of_finrank_one hL
        (fun h0 ↦ hw_ne (by simpa using congrArg (fun u : L ↦ Q (u : V)) h0) : (⟨w, hwL⟩ : L) ≠ 0)
      rw [← hsp] at huL; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huL
      exact husq (by rw [Q.map_smul, smul_eq_mul, ← _root_.sq]; exact (IsSquare.sq c).mul hsq)
    · rintro ⟨hnot, hns⟩; push Not at hnot hns
      obtain ⟨w, hwL, hw_ne⟩ := hnot; exact ⟨w, hwL, hw_ne, hns w hwL⟩
  classical
  have hcard := Nat.card_congr ({
    toFun := fun ⟨L, hL, hnot⟩ ↦
      if hsq : ∃ w ∈ L, ¬ IsSquare (Q w) then Sum.inr ⟨L, hL, hsq⟩
      else Sum.inl ⟨L, hL, (hdisj L hL).mpr ⟨hnot, hsq⟩⟩
    invFun := Sum.elim (fun ⟨L, hL, hw⟩ ↦ ⟨L, hL, ((hdisj L hL).mp hw).1⟩)
      (fun ⟨L, hL, hw⟩ ↦ ⟨L, hL, fun hall ↦ by
        obtain ⟨w, hwL, hwnsq⟩ := hw; exact hwnsq (by rw [hall w hwL]; exact IsSquare.zero)⟩)
    left_inv := fun ⟨L, hL, hnot⟩ ↦ by by_cases hsq : ∃ w ∈ L, ¬ IsSquare (Q w) <;> simp [hsq]
    right_inv := fun x ↦ by
      rcases x with ⟨L, hL, hw⟩ | ⟨L, hL, hw⟩ <;> [simp [((hdisj L hL).mp hw).2]; simp [hw]] } :
    {L : Submodule K V // Module.finrank K L = 1 ∧ ¬ ∀ v ∈ L, Q v = 0} ≃
      {L : Submodule K V // Module.finrank K L = 1 ∧ ∃ w ∈ L, Q w ≠ 0 ∧ IsSquare (Q w)} ⊕
      {L : Submodule K V // Module.finrank K L = 1 ∧ ∃ w ∈ L, ¬ IsSquare (Q w)})
  rw [Nat.card_sum] at hcard; have hsq := natCard_square_nonsingular_line hQ hm hdim; omega

private lemma formClass_hyperbolicPi_eq_nsmul {K : Type*} [Field K] [Invertible (2 : K)] (m : ℕ)
    (hm : (hyperbolicPi K m).Nondegenerate) :
    TauCeti.formClass (hyperbolicPi K m) hm = m • TauCeti.hyperbolicClass K := by
  induction m with
  | zero => exact (TauCeti.formClass_eq_zero_iff _ hm).mpr (by simp [Module.finrank_pi_fintype])
  | succ m ih =>
    have hm' :=
      nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K m)
    have hP : (hyperbolicPlane K).Nondegenerate :=
      nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPlane_nondegenerate K)
    have heqv : ((hyperbolicPlane K).prod (hyperbolicPi K m)).Equivalent
        (hyperbolicPi K (m + 1)) := by
      rw [hyperbolicPi_def K m, hyperbolicPi_def K (m + 1)]
      exact ⟨QuadraticMap.IsometryEquiv.consPi fun _ ↦ hyperbolicPlane K⟩
    have hfc : TauCeti.formClass (hyperbolicPi K (m + 1)) hm =
        TauCeti.formClass ((hyperbolicPlane K).prod (hyperbolicPi K m)) (hP.prod hm') :=
      (TauCeti.formClass_eq_iff _ hm _ (hP.prod hm')).mpr heqv.symm
    have heqvP : (hyperbolicPlane K).Equivalent (TauCeti.hyperbolicPlane K) := by
      have h2 : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
      let L : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
        { toFun := fun x ↦ ![(x 0 + x 1) * ⅟(2 : K), (x 0 - x 1) * ⅟(2 : K)]
          invFun := fun y ↦ ![y 0 + y 1, y 0 - y 1]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
          left_inv := fun x ↦ by
            ext i; fin_cases i
            · change (x 0 + x 1) * ⅟(2 : K) + (x 0 - x 1) * ⅟(2 : K) = x 0
              linear_combination x 0 * h2
            · change (x 0 + x 1) * ⅟(2 : K) - (x 0 - x 1) * ⅟(2 : K) = x 1
              linear_combination x 1 * h2
          right_inv := fun y ↦ by
            ext i; fin_cases i
            · change (y 0 + y 1 + (y 0 - y 1)) * ⅟(2 : K) = y 0; linear_combination y 0 * h2
            · change (y 0 + y 1 - (y 0 - y 1)) * ⅟(2 : K) = y 1; linear_combination y 1 * h2 }
      refine ⟨{ toLinearEquiv := L, map_app' := fun x ↦ ?_ }⟩
      change TauCeti.hyperbolicPlane K ![(x 0 + x 1) * ⅟(2 : K), (x 0 - x 1) * ⅟(2 : K)] =
        hyperbolicPlane K x
      rw [TauCeti.hyperbolicPlane_apply, hyperbolicPlane_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (x 0 * x 1) * (2 * ⅟(2 : K) + 1) * h2
    have hfcP : TauCeti.formClass (hyperbolicPlane K) hP = TauCeti.hyperbolicClass K := by
      rw [← TauCeti.formClass_hyperbolicPlane (K := K)]
      exact (TauCeti.formClass_eq_iff _ hP _ _).mpr heqvP
    rw [hfc, TauCeti.formClass_prod (hyperbolicPlane K) hP (hyperbolicPi K m) hm',
      ih hm', hfcP, succ_nsmul']

/-- Over a finite field `K` of odd characteristic (`Invertible (2 : K)`), the number of isotropic
vectors in an odd-dimensional (`2 * m + 1`) polar-nondegenerate quadratic space is
`Nat.card K ^ (2 * m)`. -/
theorem natCard_preimage_zero_odd {K V : Type*} [Field K] [Finite K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hdim : Module.finrank K V = 2 * m + 1) :
    Nat.card {v : V // Q v = 0} = Nat.card K ^ (2 * m) := by
  have hnd := nondegenerate_of_polarBilin_nondegenerate hQ
  obtain ⟨p, hp_ani, hp_dim, hp_eq⟩ :=
    QuadraticForm.exists_equivalent_hyperbolicPresentation_prod Q hnd
  have hp_le : p.1 ≤ 2 := by
    by_contra! hgt; exact QuadraticForm.not_anisotropic_of_finite_of_finrank_ge_three
      (TauCeti.presentedForm p) (by simp; omega) hp_ani
  have hp1 : p.1 = 1 := by omega
  have hwi : TauCeti.RegularFormClass.wittIndex (TauCeti.formClass Q hnd) = m := by omega
  let u : Kˣ := p.2 ⟨0, by omega⟩
  have hpu : (TauCeti.presentedForm p).Equivalent ((u : K) • QuadraticMap.sq) := by
    let L : (Fin p.1 → K) ≃ₗ[K] K :=
      { toFun := fun f ↦ f ⟨0, by omega⟩, invFun := fun k _ ↦ k,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl,
        left_inv := fun f ↦ by ext i; rw [show i = ⟨0, by omega⟩ from Fin.ext (by omega)] }
    refine ⟨{ toLinearEquiv := L, map_app' := fun f ↦ ?_ }⟩
    have huniv : (Finset.univ : Finset (Fin p.1)) = {⟨0, by omega⟩} := by
      ext i; simp [Fin.ext_iff]; omega
    simp [TauCeti.presentedForm_apply, huniv, u, L, QuadraticMap.sq_apply, smul_eq_mul]
  rw [hwi] at hp_eq
  have hH_equiv : (TauCeti.presentedForm (TauCeti.hyperbolicPresentation K m)).Equivalent
      (hyperbolicPi K m) := by
    have hnd2 :=
      nondegenerate_of_polarBilin_nondegenerate (polarBilin_hyperbolicPi_nondegenerate K m)
    rw [← TauCeti.formClass_eq_iff _ (TauCeti.nondegenerate_presentedForm _) _ hnd2,
      TauCeti.formClass_presentedForm, TauCeti.mk_hyperbolicPresentation,
      formClass_hyperbolicPi_eq_nsmul m hnd2]
  have hprod_eq : Q.Equivalent
      (((u : K) • (QuadraticMap.sq : QuadraticForm K K)).prod (hyperbolicPi K m)) :=
    hp_eq.trans ((hH_equiv.prod hpu).trans ⟨QuadraticMap.IsometryEquiv.prodComm _ _⟩)
  rw [natCard_preimage_eq_of_equivalent hprod_eq 0]
  have hrec : ∀ k : ℕ, Nat.card {x : K × (Fin k → Fin 2 → K) //
      (((u : K) • (QuadraticMap.sq : QuadraticForm K K)).prod (hyperbolicPi K k)) x = 0} =
      Nat.card K ^ (2 * k) := fun k ↦ by
    induction k with
    | zero =>
      have h0 : {x : K × (Fin 0 → Fin 2 → K) //
          (((u : K) • (QuadraticMap.sq : QuadraticForm K K)).prod (hyperbolicPi K 0)) x = 0} ≃
          {x : K // x = 0} :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
            suffices (u : K) * (x.1 * x.1) = 0 from
              mul_self_eq_zero.mp ((mul_eq_zero.mp this).resolve_left u.ne_zero)
            simpa [hyperbolicPi_apply, smul_eq_mul] using hx⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨(x, 0), by simp [hx, hyperbolicPi_apply]⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      let _ : Unique {x : K // x = 0} := ⟨⟨0, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
      rw [Nat.card_congr h0, Nat.card_unique (α := {x : K // x = 0})]; simp
    | succ k ih =>
      rw [natCard_preimage_eq_of_equivalent
          (prod_hyperbolicPi_succ_equivalent ((u : K) • (QuadraticMap.sq : QuadraticForm K K)) k) 0,
        natCard_preimage_prod_hyperbolicPlane, ih]
      have hV : Nat.card (K × (Fin k → Fin 2 → K)) = Nat.card K ^ (2 * k + 1) := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]; ring
      rw [hV]; have hq1 : 1 ≤ Nat.card K := Nat.card_pos; zify [hq1]; ring
  exact hrec m

end LevelSetCounting

/-! ### 2. Bereczky's irreducible isometry theorem -/

section Bereczky

private lemma ker_aeval_inv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (a : Polynomial K) :
    ∀ w ∈ LinearMap.ker (Polynomial.aeval T a),
      T w ∈ LinearMap.ker (Polynomial.aeval T a) := fun w hw ↦ by
  rw [LinearMap.mem_ker] at hw ⊢
  have hcomm : Polynomial.aeval (R := K) T Polynomial.X * Polynomial.aeval T a =
      Polynomial.aeval T a * Polynomial.aeval (R := K) T Polynomial.X := by
    rw [← map_mul, mul_comm, map_mul]
  rw [Polynomial.aeval_X] at hcomm
  rw [← mul_apply_eq_comp, ← hcomm, mul_apply_eq_comp, hw, map_zero]

private lemma irreducible_minpoly_of_irreducible_end {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Nontrivial V] (T : V →ₗ[K] V)
    (hirr : ∀ W : Submodule K V, (∀ w ∈ W, T w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Irreducible (minpoly K T) ∧ minpoly K T = T.charpoly := by
  let μ := minpoly K T; have hT_int : IsIntegral K T := Algebra.IsIntegral.isIntegral T
  have hμ_mon : μ.Monic := minpoly.monic hT_int; have hμ_ne : μ ≠ 0 := hμ_mon.ne_zero
  have : Nontrivial (Module.End K V) := ⟨⟨1, 0, fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (by simpa using LinearMap.congr_fun h v)⟩⟩
  have hμ_nu : ¬ IsUnit μ := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hT_int; omega
  have hirr_μ : Irreducible μ := by
    refine ⟨hμ_nu, fun a b hab ↦ ?_⟩
    rcases hirr _ (ker_aeval_inv T a) with hbot | htop
    · left; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hw0 : Polynomial.aeval T a v₀ ≠ 0 := fun hz ↦
        hv₀ (LinearMap.ker_eq_bot.mp hbot (by simp [hz]))
      have hmem : Polynomial.aeval T a v₀ ∈ LinearMap.ker (Polynomial.aeval T b) := by
        rw [LinearMap.mem_ker]; change (Polynomial.aeval T b * Polynomial.aeval T a) v₀ = 0
        rw [← map_mul, mul_comm, ← hab, minpoly.aeval, LinearMap.zero_apply]
      have hWb_ne : LinearMap.ker (Polynomial.aeval T b) ≠ ⊥ := fun hbt ↦
        hw0 (by rwa [hbt, Submodule.mem_bot] at hmem)
      have hWb_top := (hirr _ (ker_aeval_inv T b)).resolve_left hWb_ne
      obtain ⟨c, hc⟩ : μ ∣ b := minpoly.dvd K T (LinearMap.ext fun v ↦
        (hWb_top ▸ Submodule.mem_top : v ∈ LinearMap.ker (Polynomial.aeval T b)))
      exact isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ hμ_ne
        (by rw [mul_left_comm, ← hc, ← hab, mul_one])⟩
    · right
      obtain ⟨c, hc⟩ : μ ∣ a := minpoly.dvd K T (LinearMap.ext fun v ↦
        (htop ▸ Submodule.mem_top : v ∈ LinearMap.ker (Polynomial.aeval T a)))
      exact isUnit_iff_exists_inv'.mpr ⟨c, mul_left_cancel₀ hμ_ne
        (by rw [← mul_assoc, ← hc, ← hab, mul_one])⟩
  have hdvd_cp : μ ∣ T.charpoly := minpoly.dvd K T (LinearMap.aeval_self_charpoly T)
  have hle_deg : Module.finrank K V ≤ μ.natDegree := by
    classical
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let S : Finset V := Finset.univ.image fun i : Fin μ.natDegree ↦
      Polynomial.aeval T ((Polynomial.X : Polynomial K) ^ i.1) v₀
    let cyc : Submodule K V := Submodule.span K (S : Set V)
    have hcyc_top : cyc = ⊤ := by
      let W : Submodule K V :=
        { carrier := {v | ∃ p : Polynomial K, Polynomial.aeval T p v₀ = v}
          add_mem' := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, by simp [map_add, hp, hq]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := fun c _ ⟨p, hp⟩ ↦ ⟨Polynomial.C c * p, by simp [map_mul, hp]⟩ }
      have hW_top := (hirr W fun w ⟨p, hp⟩ ↦ ⟨Polynomial.X * p, by
        rw [map_mul, Polynomial.aeval_X]; change T (Polynomial.aeval T p v₀) = _; rw [hp]⟩
        ).resolve_left fun hbt ↦
          hv₀ (by have h1 : v₀ ∈ W := ⟨1, by simp⟩; rwa [hbt, Submodule.mem_bot] at h1)
      rw [eq_top_iff]; intro v _
      obtain ⟨p, rfl⟩ : v ∈ W := hW_top ▸ Submodule.mem_top
      let r := p %ₘ μ
      have hμ_aeval : Polynomial.aeval T μ = 0 := minpoly.aeval K T
      have hr_eq : Polynomial.aeval T p v₀ = Polynomial.aeval T r v₀ := by
        conv_lhs => rw [← Polynomial.modByMonic_add_div p μ]
        simp [r, map_add, map_mul, hμ_aeval]
      have hlt : r.natDegree < μ.natDegree :=
        Polynomial.natDegree_modByMonic_lt p hμ_mon (fun h1 ↦ hμ_nu (h1 ▸ isUnit_one))
      rw [hr_eq, Polynomial.as_sum_range' r μ.natDegree hlt, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem cyc fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, ← Algebra.smul_def,
        LinearMap.smul_apply]
      exact cyc.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin μ.natDegree)))))
    have hle : Module.finrank K cyc ≤ S.card := finrank_span_finset_le_card (R := K) S
    rw [hcyc_top, finrank_top] at hle
    exact hle.trans (Finset.card_image_le.trans (by rw [Finset.card_fin]))
  have hcp_mon : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hdeg_eq : μ.natDegree = T.charpoly.natDegree := le_antisymm
    (Polynomial.natDegree_le_of_dvd hdvd_cp hcp_mon.ne_zero)
    (by rwa [LinearMap.charpoly_natDegree T])
  exact ⟨hirr_μ, (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hμ_mon hcp_mon hdvd_cp
    hdeg_eq.symm.le).symm⟩

private lemma adjoinRoot_ne_algebraMap_of_irreducible {K : Type*} [Field K] {f : Polynomial K}
    (hf_irr : Irreducible f) (hf_deg : 2 ≤ f.natDegree) (a : K) :
    AdjoinRoot.root f ≠ algebraMap K (AdjoinRoot f) a := by
  intro ha; let _ : Fact (Irreducible f) := ⟨hf_irr⟩
  have hev : f.eval a = 0 := by
    have hevA : Polynomial.aeval a f = 0 := (algebraMap K (AdjoinRoot f)).injective (by
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ← ha, Polynomial.aeval_def,
        AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root])
    simpa [Polynomial.aeval_def] using hevA
  obtain ⟨u, hu⟩ : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.mpr hev
  have hu0 : u ≠ 0 := fun h0 ↦ hf_irr.ne_zero (by rw [hu, h0, mul_zero])
  have hdeg_u := congrArg Polynomial.natDegree hu
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hu0,
    Polynomial.natDegree_X_sub_C] at hdeg_u
  have hu_u : IsUnit u := (hf_irr.isUnit_or_isUnit hu).resolve_left fun hX ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hX; simp at this
  have hdu := Polynomial.natDegree_eq_zero_of_isUnit hu_u; omega

private lemma natCard_preimage_zero_of_trace_involution {K L : Type*} [Field K] [Finite K]
    [Field L] [Finite L] [Algebra K L] {m : ℕ} (hm1 : 1 ≤ m)
    (hdimL : Module.finrank K L = 2 * m) (τ : L ≃ₐ[K] L) (hτ_inv : Function.Involutive τ)
    (hτ_ne : τ.toRingHom ≠ RingHom.id L) (QL : QuadraticForm K L) (c : L) (hc_ne : c ≠ 0)
    (hc_fix : τ c = c)
    (hBL_tr : ∀ x y : L, QL.polarBilin x y = Algebra.trace K L (c * x * τ y))
    (α : L) (hα_ne : α ≠ 0) (hα1_ne : α - 1 ≠ 0) (hτα : τ α = α⁻¹)
    (hQL_α : ∀ x : L, QL (α * x) = QL x) :
    (Nat.card {x : L // QL x = 0} : ℤ) =
      (Nat.card K : ℤ) ^ (2 * m - 1) - ((Nat.card K : ℤ) - 1) * (Nat.card K : ℤ) ^ (m - 1) := by
  classical
  have : FiniteField.IsQuadraticInvolution τ.toRingHom := ⟨hτ_inv, hτ_ne⟩
  let F := τ.toRingHom.eqLocusField (RingHom.id L)
  let cF : F := ⟨c, RingHom.mem_eqLocusField.mpr hc_fix⟩
  have hcF_ne : cF ≠ 0 := fun h0 ↦ hc_ne (congrArg Subtype.val h0)
  let toF : K →+* F :=
    { toFun := fun k ↦ ⟨algebraMap K L k, RingHom.mem_eqLocusField.mpr (τ.commutes k)⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra K F := toF.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Finite F := Subtype.finite
  have : FiniteDimensional K F := Module.Finite.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl
       map_smul' := fun k x ↦ by
         change algebraMap K L k * (x : L) = k • (x : L); rw [Algebra.smul_def] } : F →ₗ[K] L)
    Subtype.val_injective
  have hFL_dim : Module.finrank F L = 2 :=
    FiniteField.IsQuadraticInvolution.finrank_eqLocusField_eq_two (σ := τ.toRingHom)
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hKF_dim : Module.finrank K F = m := by
    have hKL := Module.finrank_mul_finrank K F L; rw [hFL_dim, hdimL] at hKL; omega
  have hQL_norm : ∀ x : L, QL x = Algebra.trace K F (cF * τ.toRingHom.relNorm hτ_inv x) := by
    by_cases h2 : (2 : K) = 0
    · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
      obtain ⟨a, ha⟩ := FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := τ.toRingHom) cF
      have ha_eq : a + τ a = c := by
        have ha' := congrArg Subtype.val ha; rwa [RingHom.coe_relTrace_apply] at ha'
      have hexp : ∀ u v : L,
          Algebra.trace K L (a * (u + v) * τ (u + v)) - Algebra.trace K L (a * u * τ u) -
            Algebra.trace K L (a * v * τ v) = Algebra.trace K L (a * u * τ v + a * v * τ u) :=
        fun u v ↦ by rw [← map_sub, ← map_sub]; congr 1; simp only [map_add]; ring
      let Q1 : QuadraticForm K L := QuadraticMap.ofPolar
        (fun x ↦ Algebra.trace K L (a * x * τ x))
        (fun k x ↦ by
          simp only [smul_eq_mul, Algebra.smul_def, map_mul, τ.commutes]
          rw [show a * (algebraMap K L k * x) * (algebraMap K L k * τ x) =
              algebraMap K L (k * k) * (a * x * τ x) by rw [map_mul]; ring,
            ← Algebra.smul_def, map_smul, smul_eq_mul])
        (fun x x' y ↦ by
          simp only [QuadraticMap.polar]; rw [hexp, hexp, hexp, ← map_add]
          congr 1; simp only [map_add]; ring)
        (fun k x y ↦ by
          simp only [QuadraticMap.polar, smul_eq_mul]
          rw [hexp, hexp, Algebra.smul_def, map_mul, τ.commutes,
            show a * (algebraMap K L k * x) * τ y + a * y * (algebraMap K L k * τ x) =
              algebraMap K L k * (a * x * τ y + a * y * τ x) by ring,
            ← Algebra.smul_def, map_smul, smul_eq_mul])
      have hQ1_pol : ∀ x y : L, Q1.polarBilin x y = QL.polarBilin x y := fun x y ↦ by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; dsimp only [Q1]
        rw [QuadraticMap.ofPolar_apply, QuadraticMap.ofPolar_apply, QuadraticMap.ofPolar_apply,
          hexp, hBL_tr, map_add, show Algebra.trace K L (a * y * τ x) =
            Algebra.trace K L (τ a * x * τ y) from by
            rw [← Algebra.trace_eq_of_algEquiv τ (a * y * τ x)]; congr 1
            rw [map_mul, map_mul, hτ_inv]; ring, ← map_add]
        congr 1; linear_combination (x * τ y) * ha_eq
      let Δ : QuadraticForm K L := QL - Q1
      have hΔ_add : ∀ x y : L, Δ (x + y) = Δ x + Δ y := fun x y ↦ by
        have hpol0 : QuadraticMap.polar Δ x y = 0 := by
          change Δ (x + y) - Δ x - Δ y = 0; simp only [Δ, sub_apply]
          rw [show (QL (x + y) - Q1 (x + y)) - (QL x - Q1 x) - (QL y - Q1 y) =
              QL.polarBilin x y - Q1.polarBilin x y by
                simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; ring,
            hQ1_pol, sub_self]
        rw [QuadraticMap.map_add (⇑Δ) x y, hpol0, add_zero]
      have hΔ_α : ∀ x : L, Δ (α * x) = Δ x := fun x ↦ by
        simp only [Δ, sub_apply, hQL_α]; dsimp only [Q1]; simp only [QuadraticMap.ofPolar_apply]
        congr 2; rw [map_mul, hτα, show a * (α * x) * (α⁻¹ * τ x) = (α * α⁻¹) * (a * x * τ x) by
          ring, mul_inv_cancel₀ hα_ne, one_mul]
      have hΔ_0 : ∀ z : L, Δ z = 0 := fun z ↦ by
        let x := (α - 1)⁻¹ * z
        rw [show z = α * x + (-1 : K) • x by
            rw [neg_smul, one_smul, ← sub_eq_add_neg, show α * x - x = (α - 1) * x by ring,
              mul_inv_cancel_left₀ hα1_ne],
          hΔ_add, Δ.map_smul, smul_eq_mul, show (-1 : K) * (-1 : K) = 1 by ring, one_mul, hΔ_α,
          CharTwo.add_self_eq_zero]
      intro x; rw [sub_eq_zero.mp (hΔ_0 x)]; dsimp only [Q1]; rw [QuadraticMap.ofPolar_apply]
      rw [show (a * x * τ x : L) = a * algebraMap F L (τ.toRingHom.relNorm hτ_inv x) from
          mul_assoc a x (τ x), ← Algebra.trace_trace (R := K) (S := F) (T := L)]
      congr 1; rw [show a * algebraMap F L (τ.toRingHom.relNorm hτ_inv x) =
        τ.toRingHom.relNorm hτ_inv x • a by rw [Algebra.smul_def]; ring,
        map_smul, smul_eq_mul, ← RingHom.relTrace_eq_algebraTrace hτ_inv hτ_ne, ha, mul_comm]
    · intro x
      have h2Q : (2 : K) * QL x = QL.polarBilin x x := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
          Nat.cast_ofNat]
      rw [hBL_tr, show (c * x * τ x : L) = algebraMap F L (cF * τ.toRingHom.relNorm hτ_inv x) from
          by change c * x * τ x = c * (x * τ x); ring,
        ← Algebra.trace_trace (R := K) (S := F) (T := L), Algebra.trace_algebraMap, hFL_dim,
        two_nsmul, map_add, ← two_mul] at h2Q
      exact mul_left_cancel₀ h2 h2Q
  let φTr : F →ₗ[K] K :=
    { toFun := fun y ↦ Algebra.trace K F (cF * y)
      map_add' := fun _ _ ↦ by rw [mul_add, map_add]
      map_smul' := fun _ _ ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
  have hφTr_surj : Function.Surjective φTr := fun k ↦ by
    obtain ⟨y, hy⟩ := FiniteField.trace_surjective (K := K) (L := F) k
    exact ⟨cF⁻¹ * y, by dsimp [φTr]; rw [mul_inv_cancel_left₀ hcF_ne, hy]⟩
  have hker_dim : Module.finrank K (LinearMap.ker φTr) = m - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φTr
    rw [LinearMap.range_eq_top.mpr hφTr_surj, finrank_top, Module.finrank_self, hKF_dim] at hsum
    omega
  have hker_card : Nat.card (LinearMap.ker φTr) = Nat.card K ^ (m - 1) := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker φTr), hker_dim]
  have hcard_F : Nat.card F = Nat.card K ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := F), hKF_dim]
  have hfib_ker : {x : L // QL x = 0} ≃
      Σ y : LinearMap.ker φTr, {x : L // τ.toRingHom.relNorm hτ_inv x = y.1} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨τ.toRingHom.relNorm hτ_inv x,
        (LinearMap.mem_ker).mpr ((hQL_norm x).symm.trans hx)⟩, x, rfl⟩
      invFun := fun ⟨y, x, hx⟩ ↦ ⟨x, by rw [hQL_norm, hx]; exact y.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, hx⟩ ↦ by dsimp only at hx; subst hx; rfl }
  let _ := Fintype.ofFinite (LinearMap.ker φTr); rw [Nat.card_congr hfib_ker, Nat.card_sigma]
  have hsplit : (∑ y : LinearMap.ker φTr,
      Nat.card {x : L // τ.toRingHom.relNorm hτ_inv x = y.1}) =
      Nat.card {x : L // τ.toRingHom.relNorm hτ_inv x = 0} +
        ∑ y ∈ Finset.univ.erase (0 : LinearMap.ker φTr),
          Nat.card {x : L // τ.toRingHom.relNorm hτ_inv x = y.1} :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : LinearMap.ker φTr))).symm
  have hterm : ∀ y ∈ Finset.univ.erase (0 : LinearMap.ker φTr),
      Nat.card {x : L // τ.toRingHom.relNorm hτ_inv x = y.1} = Nat.card K ^ m + 1 := fun y hy ↦ by
    rw [FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_of_ne_zero (σ := τ.toRingHom)
      (fun h0 ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h0)), hcard_F]
  have hsum_nz : ∑ y ∈ Finset.univ.erase (0 : LinearMap.ker φTr),
      Nat.card {x : L // τ.toRingHom.relNorm hτ_inv x = y.1} =
      (Nat.card K ^ (m - 1) - 1) * (Nat.card K ^ m + 1) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hker_card, smul_eq_mul]
  rw [hsplit, FiniteField.IsQuadraticInvolution.natCard_relNorm_fiber_zero (σ := τ.toRingHom),
    hsum_nz]
  have h1 : 1 ≤ Nat.card K ^ (m - 1) := Nat.one_le_pow _ _ Nat.card_pos; push_cast [h1]
  have hpow : (Nat.card K : ℤ) ^ (m - 1) * (Nat.card K : ℤ) ^ m =
      (Nat.card K : ℤ) ^ (2 * m - 1) := by rw [← pow_add]; congr 1; omega
  have hqm : (Nat.card K : ℤ) ^ m = (Nat.card K : ℤ) * (Nat.card K : ℤ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  rw [show (1 : ℤ) + ((Nat.card K : ℤ) ^ (m - 1) - 1) * ((Nat.card K : ℤ) ^ m + 1) =
      (Nat.card K : ℤ) ^ (m - 1) * (Nat.card K : ℤ) ^ m +
        (Nat.card K : ℤ) ^ (m - 1) - (Nat.card K : ℤ) ^ m by ring, hpow, hqm]; ring

/-- **Bereczky's theorem (`[B pp. 187–188]`)**: over any finite field `K` (in both
characteristic `2` and odd characteristic), if a quadratic space `(V, Q)` of dimension `d ≥ 2` with
nondegenerate polar bilinear form admits an irreducible isometry `g : Q.IsometryEquiv Q`, then
`d` is even and `Q.orthogonalSign = .minus`. -/
theorem even_finrank_and_orthogonalSign_eq_minus_of_irreducible
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hd : 2 ≤ Module.finrank K V)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g : Q.IsometryEquiv Q)
    (hirr : ∀ W : Submodule K V, (∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Even (Module.finrank K V) ∧ Q.orthogonalSign = .minus := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
  let T : V →ₗ[K] V := g.toLinearMap; let f : Polynomial K := T.charpoly
  obtain ⟨hμ_irr, hμ_eq⟩ := irreducible_minpoly_of_irreducible_end T hirr
  have hf_irr : Irreducible f := by dsimp [f]; rw [← hμ_eq]; exact hμ_irr
  have hf_mon : f.Monic := LinearMap.charpoly_monic T; have hf_ne : f ≠ 0 := hf_mon.ne_zero
  have hf_deg : f.natDegree = Module.finrank K V := LinearMap.charpoly_natDegree T
  have hg_mem : g.toLinearEquiv ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
    TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun v ↦ g.map_app v
  have hf_cr : f.IsSigmaConjReciprocal (RingHom.id K) :=
    QuadraticMap.isSigmaConjReciprocal_charpoly_of_nondegenerate_polar hQ ⟨g.toLinearEquiv, hg_mem⟩
  have heven_f : Even f.natDegree := by
    rcases Polynomial.even_natDegree_or_eq_of_irreducible_of_isSigmaConjReciprocal_id hf_irr hf_cr
      with he | hX1 | hX2
    · exact he
    · exfalso; rw [hX1, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C] at hf_deg; omega
    · exfalso; rw [hX2, show (Polynomial.X + 1 : Polynomial K) = Polynomial.X - Polynomial.C (-1)
        by simp [sub_eq_add_neg], Polynomial.natDegree_X_sub_C] at hf_deg; omega
  have hevenV : Even (Module.finrank K V) := hf_deg ▸ heven_f
  refine ⟨hevenV, ?_⟩
  let m := Module.finrank K V / 2; have hm1 : 1 ≤ m := by omega
  have hm_eq : 2 * m = Module.finrank K V := by rcases hevenV with ⟨k, hk⟩; omega
  let _ : Fact (Irreducible f) := ⟨hf_irr⟩; let L := AdjoinRoot f
  have hdimL : Module.finrank K L = 2 * m := by
    rw [(AdjoinRoot.powerBasis hf_ne).finrank, AdjoinRoot.powerBasis_dim, hf_deg, hm_eq]
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have : Finite L := Finite.of_equiv _ (Module.finBasis K L).equivFun.toEquiv.symm
  let α : L := AdjoinRoot.root f
  have hα_ne : α ≠ 0 := fun h0 ↦ hf_cr.coeff_zero_ne_zero ((algebraMap K L).injective (by
    have hev : Polynomial.eval₂ (AdjoinRoot.of f) α f = 0 := AdjoinRoot.eval₂_root f
    rw [h0, Polynomial.eval₂_at_zero, ← AdjoinRoot.algebraMap_eq] at hev
    exact hev.trans (map_zero _).symm))
  let ρ : L →ₐ[K] Module.End K V :=
    Ideal.Quotient.liftₐ (Ideal.span {f}) (Polynomial.aeval T) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, LinearMap.aeval_self_charpoly T, zero_mul]
  have hρα : ρ α = T := by
    change Ideal.Quotient.lift (Ideal.span {f})
      (Polynomial.aeval T : Polynomial K →ₐ[K] _).toRingHom _ (Ideal.Quotient.mk _ Polynomial.X) = T
    rw [Ideal.Quotient.lift_mk]; exact Polynomial.aeval_X T
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let φ₀ : L →ₗ[K] V :=
    { toFun := fun z ↦ ρ z v₀
      map_add' := fun _ _ ↦ by simp [map_add], map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hφ₀_inj : Function.Injective φ₀ := (injective_iff_map_eq_zero φ₀).mpr fun z hz ↦ by
    by_contra hz0; have h1 := congrArg (fun v ↦ ρ z⁻¹ v) hz; dsimp [φ₀] at h1
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel₀ hz0, map_one, one_apply_eq_self,
      map_zero] at h1; exact hv₀ h1
  let φ : L ≃ₗ[K] V := LinearEquiv.ofBijective φ₀ ⟨hφ₀_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimL.trans hm_eq)).mp hφ₀_inj⟩
  have hφ_α : ∀ x : L, φ (α * x) = g (φ x) := fun x ↦ by
    change ρ (α * x) v₀ = T (ρ x v₀); rw [map_mul, hρα]; rfl
  let QL : QuadraticForm K L := Q.comp φ.toLinearMap
  have hQL_nd : QL.polarBilin.Nondegenerate :=
    polarBilin_nondegenerate_of_equivalent hQ ⟨⟨φ.symm, fun _ ↦ by simp [QL]⟩⟩
  have hQL_α : ∀ x : L, QL (α * x) = QL x := fun x ↦ by
    simp only [QL, QuadraticMap.comp_apply, LinearEquiv.coe_coe, hφ_α, g.map_app]
  have hBL_α : ∀ x y : L, QL.polarBilin (α * x) y = QL.polarBilin x (α⁻¹ * y) := fun x y ↦ by
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
    rw [← hQL_α (x + α⁻¹ * y), ← hQL_α (α⁻¹ * y), mul_add, mul_inv_cancel_left₀ hα_ne, hQL_α]
  have hα_root : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  have hα_inv_root : Polynomial.aeval α⁻¹ f = 0 := by
    have hrev : f.monicRev = f := by
      simpa [Polynomial.sigmaMonicRev_id] using hf_cr.sigmaMonicRev_eq
    have hev := (Polynomial.aeval_monicRev_eq_zero_iff (x := α⁻¹) hf_cr.coeff_zero_ne_zero
      (inv_ne_zero hα_ne)).mpr (by simpa using hα_root)
    rwa [hrev] at hev
  let _ := Fintype.ofFinite K
  let Frob : Gal(L/K) := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hord : orderOf Frob = 2 * m := by
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hdimL]
  have hroots_eq : ∃ r : Fin (2 * m), (Frob ^ r.1) α = α⁻¹ := by
    let img : Finset L := Finset.univ.image fun r : Fin (2 * m) ↦ (Frob ^ r.1) α
    have himg_inj : Function.Injective fun r : Fin (2 * m) ↦ (Frob ^ r.1) α := fun r₁ r₂ hr ↦ by
      have hpow : Frob ^ r₁.1 = Frob ^ r₂.1 := AlgEquiv.coe_toAlgHom_injective
        (AdjoinRoot.algHom_ext (g₁ := (Frob ^ r₁.1 : L ≃ₐ[K] L).toAlgHom)
          (g₂ := (Frob ^ r₂.1 : L ≃ₐ[K] L).toAlgHom) hr)
      have hfin := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (K := K) (L := L)).1
        (show Frob ^ (⟨r₁.1, by omega⟩ : Fin (Module.finrank K L)).1 =
          Frob ^ (⟨r₂.1, by omega⟩ : Fin (Module.finrank K L)).1 from hpow)
      exact Fin.ext (congrArg (Fin.val (n := Module.finrank K L)) hfin)
    let fL := f.map (algebraMap K L); have hfL_ne : fL ≠ 0 := Polynomial.map_ne_zero hf_ne
    have hfL_deg : fL.natDegree = 2 * m := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hf_deg, hm_eq]
    have himg_sub : img ⊆ fL.roots.toFinset := fun z hz ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL_ne, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algEquiv]
      change (Frob ^ r.1) (Polynomial.aeval α f) = 0; rw [hα_root, map_zero]
    have heq_finset : img = fL.roots.toFinset := Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injective _ himg_inj, Finset.card_fin]
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fL).trans hfL_deg.le))
    have hmem : α⁻¹ ∈ fL.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfL_ne, Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def]; exact hα_inv_root
    rw [← heq_finset, Finset.mem_image] at hmem; obtain ⟨r, _, hr⟩ := hmem; exact ⟨r, hr⟩
  obtain ⟨r, hr_eq⟩ := hroots_eq
  have hr_eq_m : r.1 = m := by
    have h2r_one : Frob ^ (2 * r.1) = 1 := AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext
      (g₁ := (Frob ^ (2 * r.1) : L ≃ₐ[K] L).toAlgHom) (g₂ := AlgHom.id K L) (by
        change (Frob ^ (2 * r.1)) α = α
        rw [two_mul, pow_add, AlgEquiv.mul_apply, hr_eq, map_inv₀, hr_eq, inv_inv]))
    have hdvd : orderOf Frob ∣ 2 * r.1 := orderOf_dvd_of_pow_eq_one h2r_one
    rw [hord] at hdvd; obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (by nlinarith [r.2])) with
      rfl | rfl
    · exfalso; have hα_inv : α = α⁻¹ := by simpa [hk] using hr_eq
      have hsq : α * α = 1 := by nth_rw 2 [hα_inv]; exact mul_inv_cancel₀ hα_ne
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1
      · exact adjoinRoot_ne_algebraMap_of_irreducible hf_irr (by omega) 1 (by simpa using h1)
      · exact adjoinRoot_ne_algebraMap_of_irreducible hf_irr (by omega) (-1) (by simpa using h1)
    · omega
  let τ : L ≃ₐ[K] L := Frob ^ m
  have hτα : τ α = α⁻¹ := by simpa [τ, hr_eq_m] using hr_eq
  have hτ_inv : Function.Involutive τ := fun x ↦ by
    have hsq : τ * τ = 1 := by dsimp [τ]; rw [← pow_add, ← two_mul, ← hord, pow_orderOf_eq_one]
    change (τ * τ) x = x; rw [hsq, AlgEquiv.one_apply]
  have hτ_ne : τ.toRingHom ≠ RingHom.id L := fun heq ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (AlgEquiv.ext fun x ↦ DFunLike.congr_fun heq x)
    rw [hord] at hdvd; have := Nat.le_of_dvd hm1 hdvd; omega
  have hBL_inv : ∀ z x y : L, QL.polarBilin (z * x) y = QL.polarBilin x (τ z * y) := by
    let S : Subalgebra K L :=
      { carrier := {z : L | ∀ x y : L, QL.polarBilin (z * x) y = QL.polarBilin x (τ z * y)}
        mul_mem' := fun {a b} ha hb x y ↦ by
          rw [mul_assoc, ha, hb]; congr 1; rw [map_mul, mul_comm (τ a) (τ b), mul_assoc]
        one_mem' := fun _ _ ↦ by simp, zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun ha hb x y ↦ by
          rw [add_mul, map_add, LinearMap.add_apply, ha, hb, map_add, add_mul, map_add]
        algebraMap_mem' := fun k x y ↦ by simp only [Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, map_smul, LinearMap.smul_apply, map_one] }
    have hS_top : S = ⊤ := by
      rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top (f := f), Algebra.adjoin_le_iff,
        Set.singleton_subset_iff]
      intro x y; change QL.polarBilin (α * x) y = QL.polarBilin x (τ α * y)
      rw [hτα]; exact hBL_α x y
    intro z x y; exact (hS_top ▸ Algebra.mem_top : z ∈ S) x y
  have htf_nd := _root_.traceForm_nondegenerate K L
  have htf_bij : Function.Bijective (Algebra.traceForm K L) :=
    ⟨LinearMap.ker_eq_bot.mp htf_nd.ker_eq_bot,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := K) (V := L)).symm).mp
          (LinearMap.ker_eq_bot.mp htf_nd.ker_eq_bot)⟩
  obtain ⟨c, hc⟩ := htf_bij.2 (QL.polarBilin 1)
  have hBL_tr : ∀ x y : L, QL.polarBilin x y = Algebra.trace K L (c * x * τ y) := fun x y ↦ by
    have h1 : QL.polarBilin x y = QL.polarBilin 1 (τ y * x) := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply]; conv_lhs => rw [← mul_one y, hBL_inv y 1 x]
    have h2 : QL.polarBilin 1 (τ y * x) = Algebra.trace K L (c * (τ y * x)) := by
      simpa [Algebra.traceForm_apply] using (LinearMap.congr_fun hc (τ y * x)).symm
    rw [h1, h2]; congr 1; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ one_ne_zero (hQL_nd.1 1 fun y ↦ by
    rw [hBL_tr, h0, zero_mul, zero_mul, map_zero])
  have hc_fix : τ c = c := sub_eq_zero.mp (htf_nd.1 (τ c - c) fun y ↦ by
    rw [Algebra.traceForm_apply, sub_mul, map_sub]
    have htr : Algebra.trace K L (c * τ y) = Algebra.trace K L (τ c * y) := by
      rw [← Algebra.trace_eq_of_algEquiv τ (c * τ y), map_mul, hτ_inv]
    have h1 : QL.polarBilin y 1 = Algebra.trace K L (c * y) := by rw [hBL_tr, map_one, mul_one]
    have h2 : QL.polarBilin 1 y = Algebra.trace K L (c * τ y) := by rw [hBL_tr, mul_one]
    have hpol : QL.polarBilin y 1 = QL.polarBilin 1 y := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply]
    rw [← htr, ← h2, ← hpol, h1, sub_self])
  have hα1_ne : α - 1 ≠ 0 := sub_ne_zero.mpr (by
    simpa using adjoinRoot_ne_algebraMap_of_irreducible hf_irr (by omega) 1)
  have hfib_QL : {v : V // Q v = 0} ≃ {x : L // QL x = 0} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨φ.symm v, by simpa [QL] using hv⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by simpa [QL] using hx⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (φ.apply_symm_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (φ.symm_apply_apply _) }
  have hcard_QL0 := natCard_preimage_zero_of_trace_involution hm1 hdimL τ hτ_inv hτ_ne QL c hc_ne
    hc_fix hBL_tr α hα_ne hα1_ne hτα hQL_α
  rw [← Nat.card_congr hfib_QL] at hcard_QL0
  have hmain := natCard_preimage_zero_even_int hQ hm1 hm_eq.symm; rw [hcard_QL0] at hmain
  have hq : (1 : ℤ) < Nat.card K := by exact_mod_cast Finite.one_lt_card (α := K)
  have hpos : (0 : ℤ) < ((Nat.card K : ℤ) - 1) * (Nat.card K : ℤ) ^ (m - 1) :=
    mul_pos (by omega) (pow_pos (by omega) _)
  exact (Aschbacher.OrthogonalSign.intVal_eq_neg_one_iff _).mp
    (mul_right_cancel₀ hpos.ne' (by linear_combination -hmain))

end Bereczky

end QuadraticForm
