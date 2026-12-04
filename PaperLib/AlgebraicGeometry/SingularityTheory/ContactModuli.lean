/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.HolomorphicGerm
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra

/-!
# Contact Equivalence, Contact Moduli Ideals, and Contact Moduli Algebras

For holomorphic function germs $f, g \in \mathcal{O}_{\mathbb{C}^n, 0} =
\mathrm{analyticGerms}\;\mathbb{C}\;0$ at the origin in $\mathbb{C}^n$, this module develops
Mather's contact equivalence (`SingularityTheory.IsContactEquivalent`), the analytic Jacobian and
Tjurina invariants (`analyticJacobianIdeal`, `analyticTjurinaIdeal`, `AnalyticTjurinaAlgebra`,
`analyticTjurinaNumber`), the Gaffney--Hauser contact moduli ideal
$T_{\mathcal{K}}(f) = (f) + \mathfrak{m}\, j(f)$ (`contactModuliIdeal`) and contact moduli algebra
$B(f) = \mathcal{O}_{\mathbb{C}^n, 0} / T_{\mathcal{K}}(f)$ (`ContactModuliAlgebra`), and the
non-reduced point-set sharpness witness $z_0^2 \not\sim_{\mathcal{K}} z_0^3$
(`not_isContactEquivalent_sq_cube`).

## Main declarations

- `SingularityTheory.IsContactEquivalent`, `SingularityTheory.isContactEquivalent_equivalence`,
  `SingularityTheory.isContactEquivalent_iff_exists_algEquiv_units_mul`,
  `SingularityTheory.isContactEquivalent_iff_exists_algEquiv_map_span`,
  `SingularityTheory.IsContactEquivalent.germMultiplicity_eq`: contact equivalence of holomorphic
  germs, algebraic characterizations via ambient automorphisms, and multiplicity invariance.
- `SingularityTheory.analyticJacobianIdeal`,
  `SingularityTheory.analyticJacobianIdeal_eq_top_iff_mem_notMem_sq`,
  `SingularityTheory.map_analyticJacobianIdeal_algEquiv`,
  `SingularityTheory.analyticTjurinaIdeal`, `SingularityTheory.AnalyticTjurinaAlgebra`,
  `SingularityTheory.analyticTjurinaNumber`,
  `SingularityTheory.IsContactEquivalent.nonempty_analyticTjurinaAlgebra_algEquiv`,
  `SingularityTheory.IsContactEquivalent.analyticTjurinaNumber_eq`: analytic Jacobian and Tjurina
  ideals, algebras, numbers, and their automorphism/contact invariance.
- `SingularityTheory.contactModuliIdeal`, `SingularityTheory.contactModuliIdeal_eq_span_insert`,
  `SingularityTheory.contactModuliIdeal_le_iff`, `SingularityTheory.contactModuliIdeal_mul_le`,
  `SingularityTheory.contactModuliIdeal_units_mul`,
  `SingularityTheory.map_contactModuliIdeal_algEquiv`,
  `SingularityTheory.exists_fin_span_eq_contactModuliIdeal`: Gaffney--Hauser contact moduli ideal,
  explicit coordinate generators, subadditivity/submultiplicativity, unit and automorphism
  invariance, and finite `Fin (n ^ 2 + 1)` generation.
- `SingularityTheory.ContactModuliAlgebra`, `SingularityTheory.mkContactModuli`,
  `SingularityTheory.contactModuliAlgebraEquivOfMapEq`,
  `SingularityTheory.IsContactEquivalent.nonempty_contactModuliAlgebra_algEquiv`,
  `SingularityTheory.not_isContactEquivalent_sq_cube`: contact moduli algebra, contact-equivalence
  isomorphism invariance, and non-reduced nilpotency-index separation between $z_0^2$ and $z_0^3$.
-/

public section

open Filter Function Set Topology TauCeti TauCeti.analyticGerms

namespace SingularityTheory

/-! ### 1. Contact Equivalence of Holomorphic Function Germs -/

section ContactEquivalence

/-- **Contact equivalence** ($f \sim_{\mathcal{K}} g$) of holomorphic function germs
$f, g \in \mathcal{O}_{\mathbb{C}^n, 0}$: there exist an origin-fixing local biholomorphism
$\Theta \colon (\mathbb{C}^n, 0) \to (\mathbb{C}^n, 0)$ (represented as an `OpenPartialHomeomorph`
holomorphic with holomorphic inverse) and a unit germ $u \in \mathcal{O}_{\mathbb{C}^n, 0}^\times$
such that $u \cdot g = \Theta^*(f)$. -/
def IsContactEquivalent {n : ℕ} (f g : analyticGerms ℂ (0 : Fin n → ℂ)) : Prop :=
  ∃ (Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)) (h0 : 0 ∈ Θ.source)
    (hΘ0 : Θ 0 = 0) (hΘ : AnalyticOnNhd ℂ Θ Θ.source),
    AnalyticOnNhd ℂ Θ.symm Θ.target ∧
      ∃ u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ,
        (u : analyticGerms ℂ (0 : Fin n → ℂ)) * g = pullbackAlgHom Θ (hΘ 0 h0) hΘ0 f

/-- Definitional unfolding of `IsContactEquivalent`. -/
theorem isContactEquivalent_def {n : ℕ} (f g : analyticGerms ℂ (0 : Fin n → ℂ)) :
    IsContactEquivalent f g ↔
      ∃ (Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)) (h0 : 0 ∈ Θ.source)
        (hΘ0 : Θ 0 = 0) (hΘ : AnalyticOnNhd ℂ Θ Θ.source),
        AnalyticOnNhd ℂ Θ.symm Θ.target ∧
          ∃ u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ,
            (u : analyticGerms ℂ (0 : Fin n → ℂ)) * g = pullbackAlgHom Θ (hΘ 0 h0) hΘ0 f := Iff.rfl

/-- Algebraic characterization of `IsContactEquivalent` via $\mathbb{C}$-algebra automorphisms of
$\mathcal{O}_{\mathbb{C}^n, 0}$ and multiplication by units. -/
@[grind =]
theorem isContactEquivalent_iff_exists_algEquiv_units_mul {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent f g ↔
      ∃ (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
        (u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ),
        (u : analyticGerms ℂ (0 : Fin n → ℂ)) * g = Φ f := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Θ, h0, hΘ0, hΘ, hΘsymm, u, hu⟩
    have hΘ_at : AnalyticAt ℂ Θ 0 := hΘ 0 h0
    have hΘs_at : AnalyticAt ℂ Θ.symm 0 := hΘsymm 0 (hΘ0 ▸ Θ.map_source h0)
    have hleft : Θ.symm ∘ Θ =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
      filter_upwards [Θ.open_source.mem_nhds h0] with x hx using Θ.left_inv hx
    have hright : Θ ∘ Θ.symm =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
      filter_upwards [Θ.open_target.mem_nhds (hΘ0 ▸ Θ.map_source h0)] with y hy
        using Θ.right_inv hy
    let eqv := equivOfInverse Θ Θ.symm hΘ_at hΘs_at hΘ0 hleft hright
    have hcoe : ⇑(pullbackAlgHom Θ hΘ_at hΘ0) = ⇑eqv :=
      funext fun ψ ↦ by rw [pullbackAlgHom_apply, equivOfInverse_apply]
    refine ⟨AlgEquiv.ofBijective (pullbackAlgHom Θ hΘ_at hΘ0) (hcoe ▸ eqv.bijective), u, ?_⟩
    simpa using hu
  · rintro ⟨Φ, u, hu⟩
    obtain ⟨Θ, h0, hΘ0, hΘ, hΘsymm, hΦ, -⟩ := exists_openPartialHomeomorph_of_algEquiv Φ
    exact ⟨Θ, h0, hΘ0, hΘ, hΘsymm, u, hu.trans (hΦ f)⟩

private lemma map_ringEquiv_mem_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (Φ : R ≃+* S) (I : Ideal R) (y : S) : y ∈ Ideal.map (Φ : R →+* S) I ↔ Φ.symm y ∈ I := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [Ideal.map] at hy
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_add]; exact I.add_mem hx₁ hx₂)
      (fun s x _ hx ↦ by rw [smul_eq_mul, map_mul]; exact I.mul_mem_left _ hx) hy
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz
  · rw [← Φ.apply_symm_apply y]
    exact Ideal.mem_map_of_mem (Φ : R →+* S) hy

private lemma map_algEquiv_mem_iff {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] (Φ : A ≃ₐ[k] B) (I : Ideal A) (b : B) :
    b ∈ Ideal.map Φ.toRingHom I ↔ Φ.symm b ∈ I :=
  map_ringEquiv_mem_iff Φ.toRingEquiv I b

private lemma map_algEquiv_apply_mem_iff {k A B : Type*} [CommSemiring k] [CommSemiring A]
    [CommSemiring B] [Algebra k A] [Algebra k B] (Φ : A ≃ₐ[k] B) (I : Ideal A) (a : A) :
    Φ a ∈ Ideal.map Φ.toRingHom I ↔ a ∈ I := by
  rw [map_algEquiv_mem_iff, Φ.symm_apply_apply]

/-- Principal-ideal characterization of `IsContactEquivalent`: two germs $f, g$ are contact
equivalent if and only if some $\mathbb{C}$-algebra automorphism of $\mathcal{O}_{\mathbb{C}^n, 0}$
maps $(f)$ onto $(g)$. -/
@[grind =] theorem isContactEquivalent_iff_exists_algEquiv_map_span {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent f g ↔
      ∃ Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ),
        Ideal.map Φ.toRingHom (Ideal.span {f}) = Ideal.span {g} := by
  rw [isContactEquivalent_iff_exists_algEquiv_units_mul]
  refine ⟨fun ⟨Φ, u, hu⟩ ↦ ⟨Φ, ?_⟩, fun ⟨Φ, hspan⟩ ↦ ?_⟩
  · rw [Ideal.map_span, Set.image_singleton]
    have hΦf : Φ.toRingHom f = Φ f := rfl
    rw [hΦf, ← hu, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]
  · rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at hspan
    obtain ⟨u, hu⟩ := hspan.symm
    exact ⟨Φ, u, by rw [mul_comm, hu]; rfl⟩

/-- Reflexivity of `IsContactEquivalent`. -/
@[refl] theorem IsContactEquivalent.refl {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    IsContactEquivalent f f :=
  isContactEquivalent_iff_exists_algEquiv_map_span.mpr ⟨AlgEquiv.refl, Ideal.map_id _⟩

/-- Symmetry of `IsContactEquivalent`. -/
@[symm] theorem IsContactEquivalent.symm {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : IsContactEquivalent f g) : IsContactEquivalent g f := by
  obtain ⟨Φ, hspan⟩ := isContactEquivalent_iff_exists_algEquiv_map_span.mp h
  refine isContactEquivalent_iff_exists_algEquiv_map_span.mpr ⟨Φ.symm, ?_⟩
  rw [← hspan, Ideal.map_map]
  have hcomp : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ Φ.symm_apply_apply x
  rw [hcomp, Ideal.map_id]

/-- Transitivity of `IsContactEquivalent`. -/
@[trans] theorem IsContactEquivalent.trans {n : ℕ} {f g h : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hfg : IsContactEquivalent f g) (hgh : IsContactEquivalent g h) :
    IsContactEquivalent f h := by
  obtain ⟨Φ₁, h₁⟩ := isContactEquivalent_iff_exists_algEquiv_map_span.mp hfg
  obtain ⟨Φ₂, h₂⟩ := isContactEquivalent_iff_exists_algEquiv_map_span.mp hgh
  refine isContactEquivalent_iff_exists_algEquiv_map_span.mpr ⟨Φ₁.trans Φ₂, ?_⟩
  have hcomp : (Φ₁.trans Φ₂).toRingHom = Φ₂.toRingHom.comp Φ₁.toRingHom := rfl
  rw [hcomp, ← Ideal.map_map, h₁, h₂]

/-- `IsContactEquivalent` is an equivalence relation on `analyticGerms ℂ (0 : Fin n → ℂ)`. -/
theorem isContactEquivalent_equivalence (n : ℕ) :
    Equivalence (IsContactEquivalent (n := n)) :=
  ⟨IsContactEquivalent.refl, IsContactEquivalent.symm, IsContactEquivalent.trans⟩

/-- Germs generating the same principal ideal in $\mathcal{O}_{\mathbb{C}^n, 0}$ are contact
equivalent. -/
theorem isContactEquivalent_of_span_eq {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : Ideal.span {f} = Ideal.span {g}) : IsContactEquivalent f g :=
  isContactEquivalent_iff_exists_algEquiv_map_span.mpr ⟨AlgEquiv.refl, by simpa using h⟩

/-- Left multiplication by a unit germ yields a contact-equivalent germ. -/
theorem isContactEquivalent_units_mul_left {n : ℕ}
    (u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ) (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    IsContactEquivalent ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) f :=
  isContactEquivalent_of_span_eq (by rw [mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit])

/-- Right multiplication by a unit germ yields a contact-equivalent germ. -/
theorem isContactEquivalent_units_mul_right {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) (u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ) :
    IsContactEquivalent (f * (u : analyticGerms ℂ (0 : Fin n → ℂ))) f :=
  isContactEquivalent_of_span_eq (Ideal.span_singleton_mul_right_unit u.isUnit f)

/-- Zero is contact equivalent only to zero on the left. -/
@[simp] theorem isContactEquivalent_zero_left {n : ℕ} {g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent 0 g ↔ g = 0 := by
  rw [isContactEquivalent_iff_exists_algEquiv_units_mul]
  refine ⟨fun ⟨Φ, u, hu⟩ ↦ ?_, fun hg ↦ ⟨AlgEquiv.refl, 1, by simp [hg]⟩⟩
  rw [map_zero] at hu; exact (mul_eq_zero.mp hu).resolve_left u.ne_zero

/-- Zero is contact equivalent only to zero on the right. -/
@[simp] theorem isContactEquivalent_zero_right {n : ℕ} {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent f 0 ↔ f = 0 := by
  refine ⟨fun h ↦ isContactEquivalent_zero_left.mp h.symm, fun hf ↦ ?_⟩
  subst hf; exact IsContactEquivalent.refl 0

/-- Contact equivalence preserves invertibility in $\mathcal{O}_{\mathbb{C}^n, 0}$. -/
theorem IsContactEquivalent.isUnit_iff {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : IsContactEquivalent f g) : IsUnit f ↔ IsUnit g := by
  obtain ⟨Φ, u, hu⟩ := isContactEquivalent_iff_exists_algEquiv_units_mul.mp h
  have hΦ : IsUnit (Φ f) ↔ IsUnit f :=
    ⟨fun huf ↦ by simpa using huf.map Φ.symm.toRingHom, fun hf ↦ hf.map Φ.toRingHom⟩
  rw [← hΦ, ← hu, Units.isUnit_units_mul]

/-- Any two unit germs in $\mathcal{O}_{\mathbb{C}^n, 0}$ are contact equivalent. -/
theorem isContactEquivalent_of_isUnit {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : IsUnit f) (hg : IsUnit g) : IsContactEquivalent f g :=
  isContactEquivalent_of_span_eq
    ((Ideal.span_singleton_eq_top.mpr hf).trans (Ideal.span_singleton_eq_top.mpr hg).symm)

/-- Contact equivalence preserves membership in the maximal ideal $\mathfrak{m}$. -/
theorem IsContactEquivalent.mem_maximalIdeal_iff {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : IsContactEquivalent f g) :
    f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ↔
      g ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, h.isUnit_iff]

private lemma map_maximalIdeal_algEquiv {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal.map Φ.toRingHom (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))) =
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  ext x
  rw [map_algEquiv_mem_iff]
  exact algHom_mem_maximalIdeal_iff Φ.symm.toAlgHom x

/-- Contact equivalence preserves membership in every power $\mathfrak{m}^k$ of the maximal
ideal. -/
theorem IsContactEquivalent.mem_maximalIdeal_pow_iff {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} (h : IsContactEquivalent f g) (k : ℕ) :
    f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k ↔
      g ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k := by
  obtain ⟨Φ, u, hu⟩ := isContactEquivalent_iff_exists_algEquiv_units_mul.mp h
  have hΦ : Φ f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k ↔
      f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k := by
    have hm : IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k =
        Ideal.map Φ.toRingHom
          (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ k) := by
      rw [Ideal.map_pow, map_maximalIdeal_algEquiv]
    exact ⟨fun hmem ↦ (map_algEquiv_apply_mem_iff Φ _ f).mp (hm ▸ hmem),
      fun hmem ↦ hm.symm ▸ (map_algEquiv_apply_mem_iff Φ _ f).mpr hmem⟩
  rw [← hΦ, ← hu, mul_comm, Ideal.mul_unit_mem_iff_mem _ u.isUnit]

/-- Contact-equivalent holomorphic germs have equal local multiplicity at the origin. -/
theorem IsContactEquivalent.germMultiplicity_eq {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : IsContactEquivalent f g) : germMultiplicity f = germMultiplicity g := by
  by_cases hf : f = 0
  · subst hf
    rw [isContactEquivalent_zero_left.mp h]
  · have hff : germMultiplicity f ≠ ⊤ := germMultiplicity_eq_top_iff.not.mpr hf
    set k := (germMultiplicity f).toNat
    have hk : germMultiplicity f = (k : ℕ∞) := (ENat.natCast_toNat hff).symm
    rw [hk, eq_comm, germMultiplicity_eq_natCast_iff]
    obtain ⟨hfk, hfk1⟩ := germMultiplicity_eq_natCast_iff.mp hk
    exact ⟨(h.mem_maximalIdeal_pow_iff k).mp hfk,
      fun hgk1 ↦ hfk1 ((h.mem_maximalIdeal_pow_iff (k + 1)).mpr hgk1)⟩

end ContactEquivalence

/-! ### 2. Analytic Jacobian and Tjurina Invariants -/

section AnalyticJacobianAndTjurina

/-- The **analytic Jacobian ideal** $j(f) = (\partial_{z_0} f, \dots, \partial_{z_{n-1}} f)$ of a
holomorphic germ $f \in \mathcal{O}_{\mathbb{C}^n, 0}$. -/
noncomputable def analyticJacobianIdeal {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal (analyticGerms ℂ (0 : Fin n → ℂ)) :=
  RingTheory.jacobianIdeal (analyticCoordDeriv n) f

/-- Definitional unfolding of `analyticJacobianIdeal` in terms of `RingTheory.jacobianIdeal`. -/
theorem analyticJacobianIdeal_def {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticJacobianIdeal f = RingTheory.jacobianIdeal (analyticCoordDeriv n) f := by rfl

/-- Every coordinate partial derivative $\partial_{z_j} f$ belongs to `analyticJacobianIdeal f`. -/
@[simp] theorem analyticCoordDeriv_mem_analyticJacobianIdeal {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) (j : Fin n) :
    analyticCoordDeriv n j f ∈ analyticJacobianIdeal f :=
  RingTheory.derivation_mem_jacobianIdeal (analyticCoordDeriv n) f j

/-- Containment characterization of `analyticJacobianIdeal f` via partial derivatives. -/
@[grind =] theorem analyticJacobianIdeal_le_iff {n : ℕ} {f : analyticGerms ℂ (0 : Fin n → ℂ)}
    {I : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} :
    analyticJacobianIdeal f ≤ I ↔ ∀ j : Fin n, analyticCoordDeriv n j f ∈ I :=
  RingTheory.jacobianIdeal_le_iff

/-- The analytic Jacobian ideal of `0` is `⊥`. -/
@[simp] theorem analyticJacobianIdeal_zero (n : ℕ) :
    analyticJacobianIdeal (0 : analyticGerms ℂ (0 : Fin n → ℂ)) = ⊥ :=
  RingTheory.jacobianIdeal_zero (analyticCoordDeriv n)

/-- The analytic Jacobian ideal of a constant scalar germ is `⊥`. -/
@[simp] theorem analyticJacobianIdeal_algebraMap {n : ℕ} (c : ℂ) :
    analyticJacobianIdeal (algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) c) = ⊥ :=
  RingTheory.jacobianIdeal_algebraMap (analyticCoordDeriv n) c

/-- For $f \in \mathfrak{m}$, the analytic Jacobian ideal $j(f)$ is the unit ideal $\top$ if and
only if $f \notin \mathfrak{m}^2$ (i.e., $f$ defines a smooth hypersurface germ at $0$). -/
theorem analyticJacobianIdeal_eq_top_iff_mem_notMem_sq {n : ℕ}
    {f : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))) :
    analyticJacobianIdeal f = ⊤ ↔
      f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  refine ⟨fun htop hsq ↦ ?_, fun hnsq ↦ ?_⟩
  · have hle : analyticJacobianIdeal f ≤ 𝔪 :=
      RingTheory.jacobianIdeal_le_of_mem_sq (analyticCoordDeriv n) hsq
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique (htop ▸ hle))
  · rw [mem_maximalIdeal_sq_iff, not_and] at hnsq
    have hdf : germFDeriv 0 f ≠ 0 := hnsq (mem_maximalIdeal_iff.mp hf)
    have hex : ∃ j : Fin n, eval 0 (analyticCoordDeriv n j f) ≠ 0 := by
      by_contra! hall
      apply hdf; ext v
      rw [germFDeriv_apply_eq_sum_eval_analyticCoordDeriv, zero_apply]
      simp [hall]
    obtain ⟨j, hj⟩ := hex
    exact Ideal.eq_top_of_isUnit_mem _ (analyticCoordDeriv_mem_analyticJacobianIdeal f j)
      (analyticGerms.isUnit_iff.mpr hj)

private noncomputable def conjDerivation {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    (D : Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ))) :
    Derivation ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (analyticGerms ℂ (0 : Fin n → ℂ)) where
  toFun φ := Φ (D (Φ.symm φ))
  map_add' φ ψ := by simp
  map_smul' c φ := by simp
  map_one_eq_zero' := by simp
  leibniz' φ ψ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, Φ.apply_symm_apply, Φ.apply_symm_apply]

private lemma map_analyticJacobianIdeal_algEquiv_le {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal.map Φ.toRingHom (analyticJacobianIdeal f) ≤ analyticJacobianIdeal (Φ f) := by
  rw [Ideal.map_le_iff_le_comap, analyticJacobianIdeal_le_iff]
  intro j
  rw [Ideal.mem_comap]
  let D := conjDerivation Φ (analyticCoordDeriv n j)
  have hD : Φ.toRingHom (analyticCoordDeriv n j f) = D (Φ f) := by
    change Φ (analyticCoordDeriv n j f) = Φ (analyticCoordDeriv n j (Φ.symm (Φ f)))
    rw [Φ.symm_apply_apply]
  rw [hD, derivation_eq_sum_analyticCoordDeriv D (Φ f)]
  exact Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_left _ _ (analyticCoordDeriv_mem_analyticJacobianIdeal (Φ f) i)

/-- **Automorphism equivariance of the analytic Jacobian ideal**: every $\mathbb{C}$-algebra
automorphism $\Phi$ of $\mathcal{O}_{\mathbb{C}^n, 0}$ maps $j(f)$ onto $j(\Phi(f))$. -/
theorem map_analyticJacobianIdeal_algEquiv {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal.map Φ.toRingHom (analyticJacobianIdeal f) = analyticJacobianIdeal (Φ f) := by
  refine le_antisymm (map_analyticJacobianIdeal_algEquiv_le Φ f) ?_
  calc analyticJacobianIdeal (Φ f)
      = Ideal.map Φ.toRingHom (Ideal.map Φ.symm.toRingHom (analyticJacobianIdeal (Φ f))) := by
          rw [Ideal.map_map]
          have hcomp : Φ.toRingHom.comp Φ.symm.toRingHom = RingHom.id _ :=
            RingHom.ext fun x ↦ Φ.apply_symm_apply x
          rw [hcomp, Ideal.map_id]
    _ ≤ Ideal.map Φ.toRingHom (analyticJacobianIdeal (Φ.symm (Φ f))) :=
          Ideal.map_mono (map_analyticJacobianIdeal_algEquiv_le Φ.symm (Φ f))
    _ = Ideal.map Φ.toRingHom (analyticJacobianIdeal f) := by rw [Φ.symm_apply_apply]

/-- The **analytic Tjurina ideal** $(f) + j(f) \subseteq \mathcal{O}_{\mathbb{C}^n, 0}$ of a
holomorphic germ $f$. -/
noncomputable def analyticTjurinaIdeal {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal (analyticGerms ℂ (0 : Fin n → ℂ)) :=
  RingTheory.tjurinaIdeal (analyticCoordDeriv n) f

/-- The **analytic Tjurina algebra** $A(f) = \mathcal{O}_{\mathbb{C}^n, 0} / ((f) + j(f))$ of a
holomorphic germ $f$. -/
def AnalyticTjurinaAlgebra {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) : Type :=
  RingTheory.TjurinaAlgebra (analyticCoordDeriv n) f

/-- Commutative ring structure on `AnalyticTjurinaAlgebra f`. -/
noncomputable instance instCommRingAnalyticTjurinaAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) : CommRing (AnalyticTjurinaAlgebra f) :=
  inferInstanceAs (CommRing (RingTheory.TjurinaAlgebra (analyticCoordDeriv n) f))

/-- Complex algebra structure on `AnalyticTjurinaAlgebra f`. -/
noncomputable instance instAlgebraComplexAnalyticTjurinaAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) : Algebra ℂ (AnalyticTjurinaAlgebra f) :=
  inferInstanceAs (Algebra ℂ (RingTheory.TjurinaAlgebra (analyticCoordDeriv n) f))

/-- Ambient germ-ring algebra structure on `AnalyticTjurinaAlgebra f`. -/
noncomputable instance instAlgebraSelfAnalyticTjurinaAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Algebra (analyticGerms ℂ (0 : Fin n → ℂ)) (AnalyticTjurinaAlgebra f) :=
  inferInstanceAs
    (Algebra (analyticGerms ℂ (0 : Fin n → ℂ))
      (RingTheory.TjurinaAlgebra (analyticCoordDeriv n) f))

/-- Scalar tower `ℂ → analyticGerms ℂ 0 → AnalyticTjurinaAlgebra f`. -/
noncomputable instance instIsScalarTowerAnalyticTjurinaAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    IsScalarTower ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (AnalyticTjurinaAlgebra f) :=
  inferInstanceAs
    (IsScalarTower ℂ (analyticGerms ℂ (0 : Fin n → ℂ))
      (RingTheory.TjurinaAlgebra (analyticCoordDeriv n) f))

/-- The **analytic Tjurina number** $\tau(f) = \dim_{\mathbb{C}} A(f)$ in
$\mathbb{N} \cup \{\infty\}$ of a holomorphic germ $f \in \mathcal{O}_{\mathbb{C}^n, 0}$. -/
noncomputable def analyticTjurinaNumber {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) : ℕ∞ :=
  RingTheory.tjurinaNumber (analyticCoordDeriv n) f

/-- Decomposition of `analyticTjurinaIdeal f` as `(f) ⊔ analyticJacobianIdeal f`. -/
theorem analyticTjurinaIdeal_eq_sup {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticTjurinaIdeal f = Ideal.span {f} ⊔ analyticJacobianIdeal f :=
  RingTheory.tjurinaIdeal_def (analyticCoordDeriv n) f

private lemma analyticTjurinaIdeal_mul_left_le {n : ℕ}
    (r f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticTjurinaIdeal (r * f) ≤ analyticTjurinaIdeal f := by
  rw [analyticTjurinaIdeal, RingTheory.tjurinaIdeal_le_iff]
  refine ⟨Ideal.mul_mem_left _ r (RingTheory.self_mem_tjurinaIdeal _ f), fun j ↦ ?_⟩
  rw [(analyticCoordDeriv n j).leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (Ideal.mul_mem_left _ r (RingTheory.derivation_mem_tjurinaIdeal _ f j))
    (Ideal.mul_mem_right _ _ (RingTheory.self_mem_tjurinaIdeal _ f))

/-- Multiplying a holomorphic germ by a unit leaves `analyticTjurinaIdeal` unchanged. -/
@[simp] theorem analyticTjurinaIdeal_units_mul {n : ℕ} (u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ)
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticTjurinaIdeal ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) = analyticTjurinaIdeal f := by
  refine le_antisymm (analyticTjurinaIdeal_mul_left_le u f) ?_
  have hu : f = ((u⁻¹ : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ) :
      analyticGerms ℂ (0 : Fin n → ℂ)) * ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  calc analyticTjurinaIdeal f
      = analyticTjurinaIdeal (((u⁻¹ : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ) :
          analyticGerms ℂ (0 : Fin n → ℂ)) * ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f)) :=
        congrArg analyticTjurinaIdeal hu
    _ ≤ analyticTjurinaIdeal ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) :=
        analyticTjurinaIdeal_mul_left_le _ _

/-- Automorphism equivariance of `analyticTjurinaIdeal`: every $\mathbb{C}$-algebra automorphism
$\Phi$ of $\mathcal{O}_{\mathbb{C}^n, 0}$ maps `analyticTjurinaIdeal f` onto
`analyticTjurinaIdeal (Φ f)`. -/
theorem map_analyticTjurinaIdeal_algEquiv {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal.map Φ.toRingHom (analyticTjurinaIdeal f) = analyticTjurinaIdeal (Φ f) := by
  rw [analyticTjurinaIdeal_eq_sup, analyticTjurinaIdeal_eq_sup, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, map_analyticJacobianIdeal_algEquiv]
  rfl

private noncomputable def tjurinaQuotientEquiv {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f : A) :
    (A ⧸ RingTheory.tjurinaIdeal D f) ≃ₐ[k] RingTheory.TjurinaAlgebra D f := by
  let p := RingTheory.mkTjurina D f
  have hker : RingTheory.tjurinaIdeal D f = RingHom.ker p.toRingHom :=
    (RingTheory.ker_mkTjurina D f).symm
  exact (Ideal.quotientEquivAlgOfEq k hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (RingTheory.mkTjurina_surjective D f))

private noncomputable def tjurinaAlgebraEquivOfMapEq {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : σ → Derivation k A A} (Φ : A ≃ₐ[k] A) {f g : A}
    (h : Ideal.map Φ.toRingHom (RingTheory.tjurinaIdeal D f) = RingTheory.tjurinaIdeal D g) :
    RingTheory.TjurinaAlgebra D f ≃ₐ[k] RingTheory.TjurinaAlgebra D g := by
  let qEquiv : (A ⧸ RingTheory.tjurinaIdeal D f) ≃ₐ[k] (A ⧸ RingTheory.tjurinaIdeal D g) :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ (RingTheory.tjurinaIdeal D f)
        ((Ideal.Quotient.mkₐ k (RingTheory.tjurinaIdeal D g)).comp Φ.toAlgHom) fun a ha ↦ by
          rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← h]
          exact Ideal.mem_map_of_mem Φ.toRingHom ha)
      (Ideal.Quotient.liftₐ (RingTheory.tjurinaIdeal D g)
        ((Ideal.Quotient.mkₐ k (RingTheory.tjurinaIdeal D f)).comp Φ.symm.toAlgHom) fun b hb ↦ by
          rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          rw [← h] at hb
          exact (map_algEquiv_mem_iff Φ _ b).mp hb)
      (AlgHom.ext fun y ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk _ (Φ (Φ.symm b)) = Ideal.Quotient.mk _ b
        rw [Φ.apply_symm_apply])
      (AlgHom.ext fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk _ (Φ.symm (Φ a)) = Ideal.Quotient.mk _ a
        rw [Φ.symm_apply_apply])
  exact (tjurinaQuotientEquiv D f).symm.trans (qEquiv.trans (tjurinaQuotientEquiv D g))

/-- Contact-equivalent holomorphic germs have $\mathbb{C}$-algebra isomorphic Tjurina algebras. -/
theorem IsContactEquivalent.nonempty_analyticTjurinaAlgebra_algEquiv {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} (h : IsContactEquivalent f g) :
    Nonempty (AnalyticTjurinaAlgebra f ≃ₐ[ℂ] AnalyticTjurinaAlgebra g) := by
  obtain ⟨Φ, u, hu⟩ := isContactEquivalent_iff_exists_algEquiv_units_mul.mp h
  have hmap : Ideal.map Φ.toRingHom (analyticTjurinaIdeal f) = analyticTjurinaIdeal g := by
    rw [map_analyticTjurinaIdeal_algEquiv, ← hu, analyticTjurinaIdeal_units_mul]
  exact ⟨tjurinaAlgebraEquivOfMapEq Φ hmap⟩

/-- Contact-equivalent holomorphic germs have equal analytic Tjurina numbers. -/
theorem IsContactEquivalent.analyticTjurinaNumber_eq {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} (h : IsContactEquivalent f g) :
    analyticTjurinaNumber f = analyticTjurinaNumber g := by
  obtain ⟨Φ, u, hu⟩ := isContactEquivalent_iff_exists_algEquiv_units_mul.mp h
  have hmap : Ideal.map Φ.toRingHom (analyticTjurinaIdeal f) = analyticTjurinaIdeal g := by
    rw [map_analyticTjurinaIdeal_algEquiv, ← hu, analyticTjurinaIdeal_units_mul]
  rw [analyticTjurinaNumber, analyticTjurinaNumber, RingTheory.tjurinaNumber_def,
    RingTheory.tjurinaNumber_def]
  exact (tjurinaAlgebraEquivOfMapEq Φ hmap).toLinearEquiv.length_eq

end AnalyticJacobianAndTjurina

/-! ### 3. Contact Moduli Ideal and Contact Moduli Algebra -/

section ContactModuli

/-- The **Gaffney--Hauser contact moduli ideal**
$T_{\mathcal{K}}(f) = (f) + \mathfrak{m}\, j(f) \subseteq \mathcal{O}_{\mathbb{C}^n, 0}$ of a
holomorphic germ $f$. -/
noncomputable def contactModuliIdeal {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal (analyticGerms ℂ (0 : Fin n → ℂ)) :=
  Ideal.span {f} ⊔
    IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * analyticJacobianIdeal f

/-- Definitional unfolding of `contactModuliIdeal`. -/
theorem contactModuliIdeal_def {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal f = Ideal.span {f} ⊔
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * analyticJacobianIdeal f := by rfl

/-- Every germ $f$ belongs to its contact moduli ideal `contactModuliIdeal f`. -/
@[simp] theorem self_mem_contactModuliIdeal {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    f ∈ contactModuliIdeal f := Ideal.mem_sup_left (Ideal.subset_span rfl)

/-- For every $m \in \mathfrak{m}$ and $j$, the product $m \, \partial_{z_j} f$ belongs to
`contactModuliIdeal f`. -/
theorem mul_analyticCoordDeriv_mem_contactModuliIdeal {n : ℕ}
    {m : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hm : m ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) (j : Fin n) :
    m * analyticCoordDeriv n j f ∈ contactModuliIdeal f :=
  Ideal.mem_sup_right (Ideal.mul_mem_mul hm (analyticCoordDeriv_mem_analyticJacobianIdeal f j))

/-- Every coordinate-weighted partial derivative $z_i \, \partial_{z_j} f$ belongs to
`contactModuliIdeal f`. -/
theorem holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) (i j : Fin n) :
    holomorphicCoord n i * analyticCoordDeriv n j f ∈ contactModuliIdeal f :=
  mul_analyticCoordDeriv_mem_contactModuliIdeal (holomorphicCoord_mem_maximalIdeal n i) f j

/-- **Explicit coordinate-generator presentation of `contactModuliIdeal`**:
$T_{\mathcal{K}}(f) = (f,\; z_i \, \partial_{z_j} f : 0 \le i, j < n)$. -/
theorem contactModuliIdeal_eq_span_insert {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal f = Ideal.span (insert f
      {φ | ∃ i j : Fin n, holomorphicCoord n i * analyticCoordDeriv n j f = φ}) := by
  refine le_antisymm ?_ ?_
  · rw [contactModuliIdeal_def, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    refine ⟨Ideal.subset_span (Set.mem_insert _ _), ?_⟩
    rw [maximalIdeal_eq_span_holomorphicCoord, analyticJacobianIdeal_def,
      RingTheory.jacobianIdeal_def, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, j, rfl⟩)
  · rw [Ideal.span_le]
    rintro φ (rfl | ⟨i, j, rfl⟩)
    · exact self_mem_contactModuliIdeal φ
    · exact holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal f i j

/-- Containment characterization of `contactModuliIdeal f` via $f$ and all products
$z_i \, \partial_{z_j} f$. -/
@[grind =] theorem contactModuliIdeal_le_iff {n : ℕ} {f : analyticGerms ℂ (0 : Fin n → ℂ)}
    {I : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} :
    contactModuliIdeal f ≤ I ↔
      f ∈ I ∧ ∀ i j : Fin n, holomorphicCoord n i * analyticCoordDeriv n j f ∈ I := by
  rw [contactModuliIdeal_eq_span_insert, Ideal.span_le, Set.insert_subset_iff]
  refine and_congr_right' ⟨fun h i j ↦ h ⟨i, j, rfl⟩, ?_⟩
  rintro h _ ⟨i, j, rfl⟩; exact h i j

/-- The contact moduli ideal of `0` is `⊥`. -/
@[simp] theorem contactModuliIdeal_zero (n : ℕ) :
    contactModuliIdeal (0 : analyticGerms ℂ (0 : Fin n → ℂ)) = ⊥ := by
  rw [contactModuliIdeal_def, Ideal.span_singleton_zero, analyticJacobianIdeal_zero,
    Submodule.mul_bot, bot_sup_eq]

/-- The contact moduli ideal of `1` is `⊤`. -/
@[simp] theorem contactModuliIdeal_one (n : ℕ) :
    contactModuliIdeal (1 : analyticGerms ℂ (0 : Fin n → ℂ)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (self_mem_contactModuliIdeal 1) isUnit_one

/-- `contactModuliIdeal f = ⊥` if and only if `f = 0`. -/
theorem contactModuliIdeal_eq_bot_iff {n : ℕ} {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    contactModuliIdeal f = ⊥ ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf ▸ contactModuliIdeal_zero n⟩
  have hf : f ∈ (⊥ : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))) :=
    h ▸ self_mem_contactModuliIdeal f
  simpa using hf

/-- `contactModuliIdeal f = ⊤` if and only if `f` is a unit in $\mathcal{O}_{\mathbb{C}^n, 0}$. -/
theorem contactModuliIdeal_eq_top_iff {n : ℕ} {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    contactModuliIdeal f = ⊤ ↔ IsUnit f := by
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  refine ⟨fun htop ↦ ?_, fun hf ↦ Ideal.eq_top_of_isUnit_mem _ (self_mem_contactModuliIdeal f) hf⟩
  by_contra hnu
  have hfm : f ∈ 𝔪 := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hle : contactModuliIdeal f ≤ 𝔪 := by
    rw [contactModuliIdeal_le_iff]
    exact ⟨hfm, fun i j ↦ Ideal.mul_mem_right _ _ (holomorphicCoord_mem_maximalIdeal n i)⟩
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique (htop ▸ hle))

/-- `contactModuliIdeal f` is contained in $\mathfrak{m}$ if and only if $f \in \mathfrak{m}$. -/
theorem contactModuliIdeal_le_maximalIdeal_iff {n : ℕ} {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    contactModuliIdeal f ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ↔
      f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  refine ⟨fun h ↦ h (self_mem_contactModuliIdeal f), fun hf ↦ ?_⟩
  rw [contactModuliIdeal_le_iff]
  exact ⟨hf, fun i j ↦ Ideal.mul_mem_right _ _ (holomorphicCoord_mem_maximalIdeal n i)⟩

/-- Whenever $f \in \mathfrak{m}^2$, the contact moduli ideal satisfies
$T_{\mathcal{K}}(f) \subseteq \mathfrak{m}^2$. -/
theorem contactModuliIdeal_le_maximalIdeal_sq_of_mem_sq {n : ℕ}
    {f : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2) :
    contactModuliIdeal f ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  rw [contactModuliIdeal_le_iff]
  refine ⟨hf, fun i j ↦ ?_⟩
  rw [pow_two]
  have hderiv : analyticCoordDeriv n j f ∈
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
    simpa only [pow_one] using analyticCoordDeriv_mem_maximalIdeal_pow j hf
  exact Ideal.mul_mem_mul (holomorphicCoord_mem_maximalIdeal n i) hderiv

/-- For any smooth germ $f \in \mathfrak{m} \setminus \mathfrak{m}^2$, the contact moduli ideal
equals the maximal ideal $\mathfrak{m}$. -/
theorem contactModuliIdeal_eq_maximalIdeal_of_mem_notMem_sq {n : ℕ}
    {f : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hnsq : f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2) :
    contactModuliIdeal f = IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  rw [contactModuliIdeal_def, (analyticJacobianIdeal_eq_top_iff_mem_notMem_sq hf).mpr hnsq,
    Ideal.mul_top, sup_eq_right, Ideal.span_singleton_le_iff_mem]
  exact hf

/-- The contact moduli ideal is contained in the analytic Tjurina ideal:
$T_{\mathcal{K}}(f) \subseteq (f) + j(f)$. -/
theorem contactModuliIdeal_le_analyticTjurinaIdeal {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal f ≤ analyticTjurinaIdeal f := by
  rw [contactModuliIdeal_def, analyticTjurinaIdeal_eq_sup]
  exact sup_le_sup_left Ideal.mul_le_right _

/-- Subadditivity of `contactModuliIdeal`:
$T_{\mathcal{K}}(f + g) \subseteq T_{\mathcal{K}}(f) \sqcup T_{\mathcal{K}}(g)$. -/
theorem contactModuliIdeal_add_le {n : ℕ} (f g : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal (f + g) ≤ contactModuliIdeal f ⊔ contactModuliIdeal g := by
  rw [contactModuliIdeal_le_iff]
  refine ⟨add_mem (Ideal.mem_sup_left (self_mem_contactModuliIdeal f))
    (Ideal.mem_sup_right (self_mem_contactModuliIdeal g)), fun i j ↦ ?_⟩
  rw [map_add, mul_add]
  exact add_mem
    (Ideal.mem_sup_left (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal f i j))
    (Ideal.mem_sup_right (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal g i j))

/-- Subtraction bound for `contactModuliIdeal`:
$T_{\mathcal{K}}(f - g) \subseteq T_{\mathcal{K}}(f) \sqcup T_{\mathcal{K}}(g)$. -/
theorem contactModuliIdeal_sub_le {n : ℕ} (f g : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal (f - g) ≤ contactModuliIdeal f ⊔ contactModuliIdeal g := by
  rw [contactModuliIdeal_le_iff]
  refine ⟨sub_mem (Ideal.mem_sup_left (self_mem_contactModuliIdeal f))
    (Ideal.mem_sup_right (self_mem_contactModuliIdeal g)), fun i j ↦ ?_⟩
  rw [map_sub, mul_sub]
  exact sub_mem
    (Ideal.mem_sup_left (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal f i j))
    (Ideal.mem_sup_right (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal g i j))

/-- **Ideal-product submultiplicativity of `contactModuliIdeal`**:
$T_{\mathcal{K}}(f g) \subseteq T_{\mathcal{K}}(f) \cdot T_{\mathcal{K}}(g)$. -/
theorem contactModuliIdeal_mul_le {n : ℕ} (f g : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal (f * g) ≤ contactModuliIdeal f * contactModuliIdeal g := by
  rw [contactModuliIdeal_le_iff]
  refine ⟨Ideal.mul_mem_mul (self_mem_contactModuliIdeal f) (self_mem_contactModuliIdeal g),
    fun i j ↦ ?_⟩
  rw [(analyticCoordDeriv n j).leibniz, smul_eq_mul, smul_eq_mul,
    show holomorphicCoord n i * (f * analyticCoordDeriv n j g + g * analyticCoordDeriv n j f) =
      f * (holomorphicCoord n i * analyticCoordDeriv n j g) +
        (holomorphicCoord n i * analyticCoordDeriv n j f) * g by ring]
  exact add_mem
    (Ideal.mul_mem_mul (self_mem_contactModuliIdeal f)
      (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal g i j))
    (Ideal.mul_mem_mul (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal f i j)
      (self_mem_contactModuliIdeal g))

/-- Left ideal-multiple monotonicity: $T_{\mathcal{K}}(r f) \subseteq T_{\mathcal{K}}(f)$. -/
theorem contactModuliIdeal_mul_left_le {n : ℕ} (r f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal (r * f) ≤ contactModuliIdeal f := by
  rw [contactModuliIdeal_le_iff]
  refine ⟨Ideal.mul_mem_left _ r (self_mem_contactModuliIdeal f), fun i j ↦ ?_⟩
  rw [(analyticCoordDeriv n j).leibniz, smul_eq_mul, smul_eq_mul,
    show holomorphicCoord n i * (r * analyticCoordDeriv n j f + f * analyticCoordDeriv n j r) =
      r * (holomorphicCoord n i * analyticCoordDeriv n j f) +
        (holomorphicCoord n i * analyticCoordDeriv n j r) * f by ring]
  exact add_mem
    (Ideal.mul_mem_left _ r (holomorphicCoord_mul_analyticCoordDeriv_mem_contactModuliIdeal f i j))
    (Ideal.mul_mem_left _ _ (self_mem_contactModuliIdeal f))

/-- Right ideal-multiple monotonicity: $T_{\mathcal{K}}(f r) \subseteq T_{\mathcal{K}}(f)$. -/
theorem contactModuliIdeal_mul_right_le {n : ℕ} (f r : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal (f * r) ≤ contactModuliIdeal f := by
  rw [mul_comm]
  exact contactModuliIdeal_mul_left_le r f

/-- Unit invariance of `contactModuliIdeal`: $T_{\mathcal{K}}(u f) = T_{\mathcal{K}}(f)$ for every
unit germ $u \in \mathcal{O}_{\mathbb{C}^n, 0}^\times$. -/
@[simp] theorem contactModuliIdeal_units_mul {n : ℕ} (u : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ)
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) = contactModuliIdeal f := by
  refine le_antisymm (contactModuliIdeal_mul_left_le (u : analyticGerms ℂ (0 : Fin n → ℂ)) f) ?_
  have hu : f = ((u⁻¹ : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ) :
      analyticGerms ℂ (0 : Fin n → ℂ)) * ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  calc contactModuliIdeal f
      = contactModuliIdeal (((u⁻¹ : (analyticGerms ℂ (0 : Fin n → ℂ))ˣ) :
          analyticGerms ℂ (0 : Fin n → ℂ)) * ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f)) :=
        congrArg contactModuliIdeal hu
    _ ≤ contactModuliIdeal ((u : analyticGerms ℂ (0 : Fin n → ℂ)) * f) :=
        contactModuliIdeal_mul_left_le _ _

/-- Principal-ideal invariance of `contactModuliIdeal`: if $(f) = (g)$ in
$\mathcal{O}_{\mathbb{C}^n, 0}$, then $T_{\mathcal{K}}(f) = T_{\mathcal{K}}(g)$. -/
theorem contactModuliIdeal_eq_of_span_eq {n : ℕ} {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : Ideal.span {f} = Ideal.span {g}) :
    contactModuliIdeal f = contactModuliIdeal g := by
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp h).symm
  rw [← hu, mul_comm, contactModuliIdeal_units_mul]

/-- **Automorphism equivariance of `contactModuliIdeal`**: every $\mathbb{C}$-algebra automorphism
$\Phi$ of $\mathcal{O}_{\mathbb{C}^n, 0}$ maps $T_{\mathcal{K}}(f)$ onto
$T_{\mathcal{K}}(\Phi(f))$. -/
theorem map_contactModuliIdeal_algEquiv {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Ideal.map Φ.toRingHom (contactModuliIdeal f) = contactModuliIdeal (Φ f) := by
  rw [contactModuliIdeal_def, contactModuliIdeal_def, Ideal.map_sup, Ideal.map_mul,
    Ideal.map_span, Set.image_singleton, map_maximalIdeal_algEquiv,
    map_analyticJacobianIdeal_algEquiv]
  rfl

/-- Explicit `Fin (n ^ 2 + 1)` generator family for `contactModuliIdeal f`, enumerating $f$
together with the $n^2$ germs $z_i \, \partial_{z_j} f$. -/
theorem exists_fin_span_eq_contactModuliIdeal {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    ∃ g : Fin (n ^ 2 + 1) → analyticGerms ℂ (0 : Fin n → ℂ),
      Ideal.span (Set.range g) = contactModuliIdeal f := by
  let e : (Fin n × Fin n) ≃ Fin (n ^ 2) :=
    finProdFinEquiv.trans (finCongr (sq n).symm)
  refine ⟨Fin.cons f (fun k ↦ holomorphicCoord n (e.symm k).1 *
    analyticCoordDeriv n (e.symm k).2 f), ?_⟩
  rw [contactModuliIdeal_eq_span_insert]
  congr 1
  ext φ
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun m ↦ Or.inr ⟨(e.symm m).1, (e.symm m).2, rfl⟩) k
  · rintro (rfl | ⟨i, j, rfl⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨(e (i, j)).succ, ?_⟩
      simp

/-- The **Gaffney--Hauser contact moduli algebra**
$B(f) = \mathcal{O}_{\mathbb{C}^n, 0} / T_{\mathcal{K}}(f)$ of a holomorphic germ $f$. -/
def ContactModuliAlgebra {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) : Type :=
  analyticGerms ℂ (0 : Fin n → ℂ) ⧸ contactModuliIdeal f

/-- Commutative ring structure on `ContactModuliAlgebra f`. -/
noncomputable instance instCommRingContactModuliAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) : CommRing (ContactModuliAlgebra f) :=
  inferInstanceAs (CommRing (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ contactModuliIdeal f))

/-- Complex algebra structure on `ContactModuliAlgebra f`. -/
noncomputable instance instAlgebraComplexContactModuliAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) : Algebra ℂ (ContactModuliAlgebra f) :=
  inferInstanceAs (Algebra ℂ (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ contactModuliIdeal f))

/-- Ambient germ-ring algebra structure on `ContactModuliAlgebra f`. -/
noncomputable instance instAlgebraSelfContactModuliAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Algebra (analyticGerms ℂ (0 : Fin n → ℂ)) (ContactModuliAlgebra f) :=
  inferInstanceAs
    (Algebra (analyticGerms ℂ (0 : Fin n → ℂ))
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ contactModuliIdeal f))

/-- Scalar tower `ℂ → analyticGerms ℂ 0 → ContactModuliAlgebra f`. -/
noncomputable instance instIsScalarTowerContactModuliAlgebra {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    IsScalarTower ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (ContactModuliAlgebra f) :=
  inferInstanceAs
    (IsScalarTower ℂ (analyticGerms ℂ (0 : Fin n → ℂ))
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ contactModuliIdeal f))

/-- The canonical $\mathbb{C}$-algebra quotient projection
$\mathcal{O}_{\mathbb{C}^n, 0} \twoheadrightarrow B(f)$. -/
noncomputable def mkContactModuli {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    analyticGerms ℂ (0 : Fin n → ℂ) →ₐ[ℂ] ContactModuliAlgebra f :=
  Ideal.Quotient.mkₐ ℂ (contactModuliIdeal f)

/-- Surjectivity of `mkContactModuli f`. -/
theorem mkContactModuli_surjective {n : ℕ} (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    Function.Surjective (mkContactModuli f) := Ideal.Quotient.mk_surjective

@[simp, grind =] theorem mkContactModuli_eq_zero_iff {n : ℕ}
    {f φ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    mkContactModuli f φ = 0 ↔ φ ∈ contactModuliIdeal f := Ideal.Quotient.eq_zero_iff_mem

/-- Equality of residue classes in `ContactModuliAlgebra f` in terms of `contactModuliIdeal f`. -/
theorem mkContactModuli_eq_iff {n : ℕ} {f φ ψ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    mkContactModuli f φ = mkContactModuli f ψ ↔ φ - ψ ∈ contactModuliIdeal f := Ideal.Quotient.eq

/-- Extensionality for $\mathbb{C}$-algebra homomorphisms out of `ContactModuliAlgebra f`. -/
@[ext] theorem contactModuliAlgebra_algHom_ext {n : ℕ} {B : Type*} [Semiring B] [Algebra ℂ B]
    {f : analyticGerms ℂ (0 : Fin n → ℂ)} {φ ψ : ContactModuliAlgebra f →ₐ[ℂ] B}
    (h : φ.comp (mkContactModuli f) = ψ.comp (mkContactModuli f)) : φ = ψ :=
  AlgHom.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := mkContactModuli_surjective f x; exact AlgHom.congr_fun h a

/-- Canonical $\mathbb{C}$-algebra isomorphism $B(f) \simeq_{\mathbb{C}} B(g)$ induced by an
ambient automorphism $\Phi$ carrying $T_{\mathcal{K}}(f)$ onto $T_{\mathcal{K}}(g)$. -/
noncomputable def contactModuliAlgebraEquivOfMapEq {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : Ideal.map Φ.toRingHom (contactModuliIdeal f) = contactModuliIdeal g) :
    ContactModuliAlgebra f ≃ₐ[ℂ] ContactModuliAlgebra g :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (contactModuliIdeal f) ((mkContactModuli g).comp Φ.toAlgHom)
      fun a ha ↦ by
        rw [AlgHom.comp_apply, mkContactModuli_eq_zero_iff, ← h]
        exact Ideal.mem_map_of_mem Φ.toRingHom ha)
    (Ideal.Quotient.liftₐ (contactModuliIdeal g) ((mkContactModuli f).comp Φ.symm.toAlgHom)
      fun b hb ↦ by
        rw [AlgHom.comp_apply, mkContactModuli_eq_zero_iff]
        rw [← h] at hb
        exact (map_algEquiv_mem_iff Φ _ b).mp hb)
    (contactModuliAlgebra_algHom_ext (AlgHom.ext fun b ↦ by
      change mkContactModuli g (Φ (Φ.symm b)) = mkContactModuli g b
      rw [Φ.apply_symm_apply]))
    (contactModuliAlgebra_algHom_ext (AlgHom.ext fun a ↦ by
      change mkContactModuli f (Φ.symm (Φ a)) = mkContactModuli f a
      rw [Φ.symm_apply_apply]))

@[simp] theorem contactModuliAlgebraEquivOfMapEq_mkContactModuli {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : Ideal.map Φ.toRingHom (contactModuliIdeal f) = contactModuliIdeal g)
    (φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliAlgebraEquivOfMapEq Φ h (mkContactModuli f φ) = mkContactModuli g (Φ φ) := by rfl

@[simp] theorem contactModuliAlgebraEquivOfMapEq_symm_mkContactModuli {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : Ideal.map Φ.toRingHom (contactModuliIdeal f) = contactModuliIdeal g)
    (ψ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    (contactModuliAlgebraEquivOfMapEq Φ h).symm (mkContactModuli g ψ) =
      mkContactModuli f (Φ.symm ψ) := by rfl

/-- Contact-equivalent holomorphic germs have $\mathbb{C}$-algebra isomorphic contact moduli
algebras. -/
theorem IsContactEquivalent.nonempty_contactModuliAlgebra_algEquiv {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} (h : IsContactEquivalent f g) :
    Nonempty (ContactModuliAlgebra f ≃ₐ[ℂ] ContactModuliAlgebra g) := by
  obtain ⟨Φ, u, hu⟩ := isContactEquivalent_iff_exists_algEquiv_units_mul.mp h
  refine ⟨contactModuliAlgebraEquivOfMapEq Φ ?_⟩
  rw [map_contactModuliIdeal_algEquiv, ← hu, contactModuliIdeal_units_mul]

end ContactModuli

/-! ### 4. Non-Reduced Point-Set Sharpness Witness -/

section SharpnessWitness

private lemma contactModuliIdeal_holomorphicCoord_sq (n : ℕ) :
    let z₀ := holomorphicCoord (n + 1) 0
    contactModuliIdeal (z₀ ^ 2) =
      Ideal.span {z₀} *
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin (n + 1) → ℂ)) := by
  intro z₀
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin (n + 1) → ℂ))
  have hz₀_mem : z₀ ∈ 𝔪 := holomorphicCoord_mem_maximalIdeal (n + 1) 0
  have hjac : analyticJacobianIdeal (z₀ ^ 2) = Ideal.span {z₀} := by
    refine le_antisymm (analyticJacobianIdeal_le_iff.mpr fun j ↦ ?_) ?_
    · rw [sq, (analyticCoordDeriv (n + 1) j).leibniz, smul_eq_mul,
        analyticCoordDeriv_holomorphicCoord]
      by_cases hj : (0 : Fin (n + 1)) = j
      · rw [ite_eq_left hj, mul_one, ← two_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [ite_eq_right hj, mul_zero, add_zero]
        exact zero_mem _
    · rw [Ideal.span_singleton_le_iff_mem]
      have hderiv0 : analyticCoordDeriv (n + 1) 0 (z₀ ^ 2) = 2 * z₀ := by
        rw [sq, (analyticCoordDeriv (n + 1) 0).leibniz, smul_eq_mul,
          analyticCoordDeriv_holomorphicCoord, ite_eq_left rfl, mul_one, two_mul]
      have hmem := analyticCoordDeriv_mem_analyticJacobianIdeal (z₀ ^ 2) 0
      rw [hderiv0] at hmem
      have hhalf := Ideal.mul_mem_left _
        (algebraMap ℂ (analyticGerms ℂ (0 : Fin (n + 1) → ℂ)) (2 : ℂ)⁻¹) hmem
      have h2 : algebraMap ℂ (analyticGerms ℂ (0 : Fin (n + 1) → ℂ)) (2 : ℂ)⁻¹ * (2 * z₀) = z₀ := by
        rw [← map_ofNat (algebraMap ℂ (analyticGerms ℂ (0 : Fin (n + 1) → ℂ))) 2, ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
      rwa [h2] at hhalf
  rw [contactModuliIdeal_def, hjac, mul_comm 𝔪 (Ideal.span {z₀}), sup_eq_right,
    Ideal.span_singleton_le_iff_mem, sq]
  exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hz₀_mem

/-- **Non-reduced point-set sharpness witness** on $\mathbb{C}^{n+1}$: the non-reduced hypersurface
germs $z_0^2$ and $z_0^3$ have the same embedded topological type at the origin (sharing the zero
locus $\{z_0 = 0\}$), yet $z_0^2$ and $z_0^3$ are not contact equivalent and their contact moduli
algebras $B(z_0^2)$ and $B(z_0^3)$ are not isomorphic as $\mathbb{C}$-algebras. -/
theorem not_isContactEquivalent_sq_cube (n : ℕ) :
    let z₀ := holomorphicCoord (n + 1) 0
    HasSameTopologicalType (fun z : Fin (n + 1) → ℂ ↦ (z 0) ^ 2)
      (fun z : Fin (n + 1) → ℂ ↦ (z 0) ^ 3) ∧
      ¬ IsContactEquivalent (z₀ ^ 2) (z₀ ^ 3) ∧
      ¬ Nonempty (ContactModuliAlgebra (z₀ ^ 2) ≃ₐ[ℂ] ContactModuliAlgebra (z₀ ^ 3)) := by
  intro z₀
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin (n + 1) → ℂ))
  have htop : HasSameTopologicalType (fun z : Fin (n + 1) → ℂ ↦ (z 0) ^ 2)
      (fun z : Fin (n + 1) → ℂ ↦ (z 0) ^ 3) :=
    hasSameTopologicalType_iff.mpr
      ⟨PartialHomeomorph.refl _, univ_mem, univ_mem, rfl, fun z _ ↦ by simp [pow_eq_zero_iff]⟩
  have hnot_iso : ¬ Nonempty (ContactModuliAlgebra (z₀ ^ 2) ≃ₐ[ℂ]
      ContactModuliAlgebra (z₀ ^ 3)) := by
    rintro ⟨e⟩
    have hnil_sq : ∀ x : ContactModuliAlgebra (z₀ ^ 2), IsNilpotent x → x ^ 2 = 0 := by
      intro x ⟨k, hk⟩
      obtain ⟨φ, rfl⟩ := mkContactModuli_surjective (z₀ ^ 2) x
      rw [← map_pow, mkContactModuli_eq_zero_iff, contactModuliIdeal_holomorphicCoord_sq] at hk ⊢
      have hφk : φ ^ k ∈ Ideal.span {z₀} := Ideal.mul_le_left hk
      have hprime : Prime z₀ := (irreducible_holomorphicCoord (n + 1) 0).prime
      have hdvd : z₀ ∣ φ := hprime.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hφk)
      obtain ⟨r, rfl⟩ := hdvd
      rw [show (z₀ * r) ^ 2 = z₀ * (r ^ 2 * z₀) by ring]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl)
        (Ideal.mul_mem_left _ _ (holomorphicCoord_mem_maximalIdeal (n + 1) 0))
    let y : ContactModuliAlgebra (z₀ ^ 3) := mkContactModuli (z₀ ^ 3) z₀
    have hy_nil : IsNilpotent (e.symm y) := by
      refine ⟨3, ?_⟩
      rw [← map_pow]
      have hy3 : y ^ 3 = 0 := by
        rw [← map_pow, mkContactModuli_eq_zero_iff]
        exact self_mem_contactModuliIdeal (z₀ ^ 3)
      rw [hy3, map_zero]
    have hy2_zero : y ^ 2 = 0 := by
      have h0 := congrArg e (hnil_sq (e.symm y) hy_nil)
      simpa [map_pow] using h0
    rw [← map_pow, mkContactModuli_eq_zero_iff] at hy2_zero
    have hle_m3 : contactModuliIdeal (z₀ ^ 3) ≤ 𝔪 ^ 3 := by
      rw [contactModuliIdeal_le_iff]
      refine ⟨Ideal.pow_mem_pow (holomorphicCoord_mem_maximalIdeal (n + 1) 0) 3, fun i j ↦ ?_⟩
      have h3 : z₀ ^ 3 ∈ 𝔪 ^ (2 + 1) :=
        Ideal.pow_mem_pow (holomorphicCoord_mem_maximalIdeal (n + 1) 0) 3
      have hd2 : analyticCoordDeriv (n + 1) j (z₀ ^ 3) ∈ 𝔪 ^ 2 :=
        analyticCoordDeriv_mem_maximalIdeal_pow j h3
      rw [show (3 : ℕ) = 1 + 2 by omega, pow_add, pow_one]
      exact Ideal.mul_mem_mul (holomorphicCoord_mem_maximalIdeal (n + 1) i) hd2
    have hz0_sq_mem : z₀ ^ 2 ∈ 𝔪 ^ 3 := hle_m3 hy2_zero
    have hX0_sq : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin (n + 1)) ℂ) ∈
        MvPolynomial.idealOfVars (Fin (n + 1)) ℂ ^ 3 := by
      rw [← mvPolynomialToGerm_mem_maximalIdeal_pow_iff, map_pow, mvPolynomialToGerm_X]
      exact hz0_sq_mem
    have hc := (MvPolynomial.mem_pow_idealOfVars_iff' 3
      (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin (n + 1)) ℂ)).mp hX0_sq (Finsupp.single 0 2)
      (by simp)
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hc
    simp at hc
  exact ⟨htop, fun hce ↦ hnot_iso hce.nonempty_contactModuliAlgebra_algEquiv, hnot_iso⟩

end SharpnessWitness

end SingularityTheory
