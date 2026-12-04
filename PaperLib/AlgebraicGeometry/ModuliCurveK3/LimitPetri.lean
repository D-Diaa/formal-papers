module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CrossingBasis

/-!
# Gieseker--Petri Injectivity on Elliptic Chains

This file proves the Eisenbud--Harris Gieseker--Petri injectivity theorem on any
`EllipticChainSpec` of genus `g ≥ 1` with non-torsion gluing difference `p - q`:

* `AlgebraicGeometry.EllipticChainSpec.ellipticChain_petri_injective`: for every canonical
  (Riemann--Roch) divisor `K'` and every divisor `D` of `F`, the Petri multiplication map
  `TauCeti.Divisor.petriMap D K'` is injective.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry

namespace EllipticChainSpec

universe u

section PetriHelpers

/-- Minimal-rank tensor decomposition of a nonzero element of `M ⊗[R] N` over a field `R`. -/
private theorem exists_li_tensor_repr {R M N : Type*} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {z : M ⊗[R] N} (hz : z ≠ 0) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (u : Fin r → M) (v : Fin r → N),
      LinearIndependent R u ∧ LinearIndependent R v ∧ z = ∑ t : Fin r, u t ⊗ₜ[R] v t := by
  classical
  have hex_all : ∀ w : M ⊗[R] N, ∃ r : ℕ, ∃ (u : Fin r → M) (v : Fin r → N),
      w = ∑ t : Fin r, u t ⊗ₜ[R] v t := by
    intro w
    refine TensorProduct.inductionOn (motive := fun w ↦
        ∃ r : ℕ, ∃ (u : Fin r → M) (v : Fin r → N), w = ∑ t : Fin r, u t ⊗ₜ[R] v t) w
      (fun x y ↦ ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩)
      (fun x y ⟨r₁, u₁, v₁, h₁⟩ ⟨r₂, u₂, v₂, h₂⟩ ↦ ?_)
    refine ⟨r₁ + r₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
    rw [h₁, h₂, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun t _ ↦ by simp [Fin.append_right]
  have hex := hex_all z
  let r : ℕ := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hr_min : ∀ r' < r, ¬ ∃ (u : Fin r' → M) (v : Fin r' → N),
      z = ∑ t : Fin r', u t ⊗ₜ[R] v t := fun r' hr' ↦ Nat.find_min hex hr'
  obtain ⟨u, v, hz_eq⟩ := hr_spec
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hz0 : z = 0 := by
      rw [hz_eq]
      exact Finset.sum_eq_zero fun t _ ↦ absurd (hr0 ▸ t.2 : t.1 < 0) (Nat.not_lt_zero _)
    exact hz hz0
  have hsum_erase_fin : ∀ (a₀ : Fin r) (gfun : Fin r → M ⊗[R] N),
      ∃ eFin : Fin (r - 1) ≃ {t : Fin r // t ≠ a₀},
        ∑ t ∈ Finset.univ.erase a₀, gfun t = ∑ i : Fin (r - 1), gfun (eFin i).1 := by
    intro a₀ gfun
    let eFin : Fin (r - 1) ≃ {t : Fin r // t ≠ a₀} :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
    refine ⟨eFin, ?_⟩
    rw [← Finset.sum_coe_sort (Finset.univ.erase a₀)]
    have h1 : ∑ s : ↥(Finset.univ.erase a₀), gfun s.1 =
        ∑ s : {t : Fin r // t ≠ a₀}, gfun s.1 :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun t ↦ by simp) _ _ fun _ ↦ rfl
    exact h1.trans (Fintype.sum_equiv eFin _ _ fun _ ↦ rfl).symm
  have hli_u : LinearIndependent R u := by
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨c, hsumc, a₀, hca₀⟩ := hdep
    have hua₀ : u a₀ = ∑ t ∈ Finset.univ.erase a₀, (-(c a₀)⁻¹ * c t) • u t := by
      have h1 : c a₀ • u a₀ = -(∑ t ∈ Finset.univ.erase a₀, c t • u t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hsumc
        exact eq_neg_of_add_eq_zero_left hsumc
      calc u a₀ = (c a₀)⁻¹ • (c a₀ • u a₀) := by rw [smul_smul, inv_mul_cancel₀ hca₀, one_smul]
        _ = (c a₀)⁻¹ • (-(∑ t ∈ Finset.univ.erase a₀, c t • u t)) := by rw [h1]
        _ = ∑ t ∈ Finset.univ.erase a₀, (-(c a₀)⁻¹ * c t) • u t := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, neg_mul, neg_smul]
    have hreduce : z = ∑ t ∈ Finset.univ.erase a₀,
        u t ⊗ₜ[R] (v t + (-(c a₀)⁻¹ * c t) • v a₀) := hz_eq.trans (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), hua₀,
        TensorProduct.sum_tmul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by
        rw [TensorProduct.smul_tmul, TensorProduct.tmul_add, add_comm])
    obtain ⟨eFin, hsum_eq⟩ := hsum_erase_fin a₀
      (fun t ↦ u t ⊗ₜ[R] (v t + (-(c a₀)⁻¹ * c t) • v a₀))
    exact hr_min (r - 1) (by omega)
      ⟨fun i ↦ u (eFin i).1, fun i ↦ v (eFin i).1 + (-(c a₀)⁻¹ * c (eFin i).1) • v a₀,
        hreduce.trans hsum_eq⟩
  have hli_v : LinearIndependent R v := by
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨c, hsumc, a₀, hca₀⟩ := hdep
    have hva₀ : v a₀ = ∑ t ∈ Finset.univ.erase a₀, (-(c a₀)⁻¹ * c t) • v t := by
      have h1 : c a₀ • v a₀ = -(∑ t ∈ Finset.univ.erase a₀, c t • v t) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hsumc
        exact eq_neg_of_add_eq_zero_left hsumc
      calc v a₀ = (c a₀)⁻¹ • (c a₀ • v a₀) := by rw [smul_smul, inv_mul_cancel₀ hca₀, one_smul]
        _ = (c a₀)⁻¹ • (-(∑ t ∈ Finset.univ.erase a₀, c t • v t)) := by rw [h1]
        _ = ∑ t ∈ Finset.univ.erase a₀, (-(c a₀)⁻¹ * c t) • v t := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul, neg_mul, neg_smul]
    have hreduce : z = ∑ t ∈ Finset.univ.erase a₀,
        (u t + (-(c a₀)⁻¹ * c t) • u a₀) ⊗ₜ[R] v t := hz_eq.trans (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), hva₀,
        TensorProduct.tmul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by
        rw [← TensorProduct.smul_tmul, TensorProduct.add_tmul, add_comm])
    obtain ⟨eFin, hsum_eq⟩ := hsum_erase_fin a₀
      (fun t ↦ (u t + (-(c a₀)⁻¹ * c t) • u a₀) ⊗ₜ[R] v t)
    exact hr_min (r - 1) (by omega)
      ⟨fun i ↦ u (eFin i).1 + (-(c a₀)⁻¹ * c (eFin i).1) • u a₀, fun i ↦ v (eFin i).1,
        hreduce.trans hsum_eq⟩
  exact ⟨r, hr1, u, v, hli_u, hli_v, hz_eq⟩

/-- Generic quadruple-sum interchange for bilinear matrix conjugation. -/
private theorem sum4_bilin_conj {R : Type*} [CommRing R] {r : ℕ}
    (G A B : Fin r → Fin r → R) (C D : Fin r → Fin r → R) (x y : Fin r) :
    ∑ a : Fin r, ∑ b : Fin r,
        (∑ s : Fin r, ∑ t : Fin r, G s t * A s a * B t b) * C a x * D b y =
      ∑ s : Fin r, ∑ t : Fin r,
        G s t * (∑ a : Fin r, A s a * C a x) * (∑ b : Fin r, B t b * D b y) := by
  have hL : ∑ a : Fin r, ∑ b : Fin r,
        (∑ s : Fin r, ∑ t : Fin r, G s t * A s a * B t b) * C a x * D b y =
      ∑ p : (Fin r × Fin r) × (Fin r × Fin r),
        G p.2.1 p.2.2 * A p.2.1 p.1.1 * B p.2.2 p.1.2 * C p.1.1 x * D p.1.2 y := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  have hR : ∑ s : Fin r, ∑ t : Fin r,
        G s t * (∑ a : Fin r, A s a * C a x) * (∑ b : Fin r, B t b * D b y) =
      ∑ q : (Fin r × Fin r) × (Fin r × Fin r),
        G q.1.1 q.1.2 * A q.1.1 q.2.1 * B q.1.2 q.2.2 * C q.2.1 x * D q.2.2 y := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fintype.sum_prod_type]
    calc G s t * (∑ a : Fin r, A s a * C a x) * (∑ b : Fin r, B t b * D b y)
        = (∑ a : Fin r, G s t * (A s a * C a x)) * (∑ b : Fin r, B t b * D b y) := by
          congr 1; rw [Finset.mul_sum]
      _ = ∑ a : Fin r, G s t * (A s a * C a x) * (∑ b : Fin r, B t b * D b y) := by
          rw [Finset.sum_mul]
      _ = ∑ a : Fin r, ∑ b : Fin r, G s t * A s a * B t b * C a x * D b y := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hL, hR]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ ↦ rfl

/-- Generic bilinear sum transformation for changing bases in a double sum. -/
private theorem sum4_bilin_eval {K E : Type*} [CommRing K] [CommRing E] [Algebra K E] {r : ℕ}
    (G P Q : Fin r → Fin r → K) (wU wV : Fin r → E) :
    ∑ a' : Fin r, ∑ b' : Fin r,
        (∑ a : Fin r, ∑ b : Fin r, G a b * P a a' * Q b b') • (wU a' * wV b') =
      ∑ a : Fin r, ∑ b : Fin r,
        G a b • ((∑ a' : Fin r, P a a' • wU a') * (∑ b' : Fin r, Q b b' • wV b')) := by
  have hL : ∑ a' : Fin r, ∑ b' : Fin r,
        (∑ a : Fin r, ∑ b : Fin r, G a b * P a a' * Q b b') • (wU a' * wV b') =
      ∑ p : (Fin r × Fin r) × (Fin r × Fin r),
        (G p.2.1 p.2.2 * P p.2.1 p.1.1 * Q p.2.2 p.1.2) • (wU p.1.1 * wV p.1.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_smul]
  have hR : ∑ a : Fin r, ∑ b : Fin r,
        G a b • ((∑ a' : Fin r, P a a' • wU a') * (∑ b' : Fin r, Q b b' • wV b')) =
      ∑ q : (Fin r × Fin r) × (Fin r × Fin r),
        (G q.1.1 q.1.2 * P q.1.1 q.2.1 * Q q.1.2 q.2.2) • (wU q.2.1 * wV q.2.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ by simp only [Algebra.smul_def, map_mul]; ring
  rw [hL, hR]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ ↦ rfl

/-- Coordinate expansion `b'.repr x i = ∑ a, b.repr x a * b'.repr (b a) i` for two bases. -/
private theorem basis_repr_change {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {r : ℕ} (b b' : Module.Basis (Fin r) R M) (x : M) (i : Fin r) :
    b'.repr x i = ∑ a : Fin r, b.repr x a * b'.repr (b a) i := by
  have h1 := congrArg (fun m : M ↦ (Finsupp.applyAddHom i) (b'.repr m)) (b.sum_repr x).symm
  rw [map_sum, map_sum] at h1
  change (Finsupp.applyAddHom i) (b'.repr x) = _
  rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ by simp

/-- Coordinates with respect to a unit-rescaled basis. -/
private theorem basis_unitsSMul_repr {R M : Type*} [Field R] [AddCommGroup M] [Module R M]
    {r : ℕ} (b : Module.Basis (Fin r) R M) (u : Fin r → Rˣ) (x : M) (a : Fin r) :
    (b.unitsSMul u).repr x a = (u a : R)⁻¹ * b.repr x a := by
  have hrepr := basis_repr_change (b.unitsSMul u) b x a
  have hdiag : ∀ i : Fin r, b.repr ((b.unitsSMul u) i) a = if i = a then (u a : R) else 0 :=
    fun i ↦ by
      rw [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul, b.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with hia <;> simp [hia]
  simp only [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
  rw [hrepr, mul_comm ((b.unitsSMul u).repr x a), ← mul_assoc, inv_mul_cancel₀ (u a).ne_zero,
    one_mul]

/-- Helper: triple product coefficient extraction for Laurent series with lower order bounds. -/
private theorem laurent_mul3_coeff {K : Type u} [Field K]
    (x y z : LaurentSeries K) (m : ℤ)
    (hx : x ≠ 0 → m ≤ x.order) (hy : y ≠ 0 → 0 ≤ y.order) (hz : z ≠ 0 → 0 ≤ z.order) :
    (∀ t < m, (x * y * z).coeff t = 0) ∧
    (x * y * z).coeff m = x.coeff m * y.coeff 0 * z.coeff 0 := by
  have hcoeff_lt2 : ∀ (p1 p2 : LaurentSeries K) (m1 m2 t : ℤ),
      (p1 ≠ 0 → m1 ≤ p1.order) → (p2 ≠ 0 → m2 ≤ p2.order) → t < m1 + m2 →
      (p1 * p2).coeff t = 0 := by
    intro p1 p2 m1 m2 t hp1 hp2 ht
    by_cases h1 : p1 = 0; · simp [h1]
    by_cases h2 : p2 = 0; · simp [h2]
    exact HahnSeries.coeff_eq_zero_of_lt_order
      (by rw [HahnSeries.order_mul h1 h2]; linarith [hp1 h1, hp2 h2])
  have hcoeff_eq2 : ∀ (p1 p2 : LaurentSeries K) (m1 m2 : ℤ),
      (p1 ≠ 0 → m1 ≤ p1.order) → (p2 ≠ 0 → m2 ≤ p2.order) →
      (p1 * p2).coeff (m1 + m2) = p1.coeff m1 * p2.coeff m2 := by
    intro p1 p2 m1 m2 hp1 hp2
    by_cases h1 : p1 = 0; · simp [h1]
    by_cases h2 : p2 = 0; · simp [h2]
    rcases lt_or_eq_of_le (hp1 h1) with hlt1 | heq1
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt1, zero_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_order
        (by rw [HahnSeries.order_mul h1 h2]; linarith [hp2 h2])
    · rcases lt_or_eq_of_le (hp2 h2) with hlt2 | heq2
      · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt2, mul_zero]
        exact HahnSeries.coeff_eq_zero_of_lt_order
          (by rw [HahnSeries.order_mul h1 h2]; linarith)
      · rw [heq1, heq2, ← HahnSeries.order_mul h1 h2, ← HahnSeries.leadingCoeff_eq,
          HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq]
  have hxy : x * y ≠ 0 → m ≤ (x * y).order := fun hxy0 ↦ by
    have h1 : x ≠ 0 := fun h0 ↦ hxy0 (by simp [h0])
    have h2 : y ≠ 0 := fun h0 ↦ hxy0 (by simp [h0])
    rw [HahnSeries.order_mul h1 h2]; linarith [hx h1, hy h2]
  refine ⟨fun t ht ↦ hcoeff_lt2 (x * y) z m 0 t hxy hz (by omega), ?_⟩
  have h1 := hcoeff_eq2 (x * y) z m 0 hxy hz
  have h2 := hcoeff_eq2 x y m 0 hx hy
  rw [add_zero] at h1 h2; rw [h1, h2]

end PetriHelpers

section MainPetri

variable {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable {hE : IsFunctionField K E} {p q : Place K E} {e g : ℕ}
variable [Field F] [Algebra (LaurentSeries K) F] {hF : IsFunctionField (LaurentSeries K) F}

/-- Componentwise Eisenbud--Harris step: on component `i : Fin g`, if `mp ≥ 2 * i`, then
`mq ≤ 2 * g - 4 - 2 * i`. -/
private theorem petri_component_step (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    (hnontors : ∀ m : ℤ, m ≠ 0 →
      ¬ (Place.orderSystem hE).LinearlyEquivalent
          (m • WeilDivisor.ofPoint p) (m • WeilDivisor.ofPoint q))
    {K' D : Divisor (LaurentSeries K) F} (hdegK : Divisor.degree K' = 2 * (g : ℤ) - 2)
    (i : Fin g)
    (hK_asp : (Place.orderSystem hE).LinearlyEquivalent (S.aspectDivisor K' i)
      ((2 * (i : ℤ)) • WeilDivisor.ofPoint p +
        (2 * (g : ℤ) - 2 - 2 * (i : ℤ)) • WeilDivisor.ofPoint q))
    {r : ℕ} {wU wV : Fin r → E} {Γ : Fin r → Fin r → K}
    (hwU_li : LinearIndependent K wU) (hwV_li : LinearIndependent K wV)
    (hwU_mem : ∀ a, wU a ∈ riemannRochSpace (S.aspectDivisor D i))
    (hwV_mem : ∀ b, wV b ∈ riemannRochSpace (S.aspectDivisor (K' - D) i))
    (hwU_pinj : Function.Injective (fun a ↦ p.ord (wU a)))
    (hwV_pinj : Function.Injective (fun b ↦ p.ord (wV b)))
    (hΓ : ∃ a b, Γ a b ≠ 0)
    (hsum0 : ∑ a : Fin r, ∑ b : Fin r, Γ a b • (wU a * wV b) = 0)
    (hmp_ge : 2 * (i : ℤ) ≤
      tensorMinOrd p wU wV Γ hΓ + S.aspectDivisor D i p + S.aspectDivisor (K' - D) i p) :
    tensorMinOrd q wU wV Γ hΓ + S.aspectDivisor D i q + S.aspectDivisor (K' - D) i q ≤
      2 * (g : ℤ) - 4 - 2 * (i : ℤ) := by
  set mp := tensorMinOrd p wU wV Γ hΓ + S.aspectDivisor D i p + S.aspectDivisor (K' - D) i p
  set mq := tensorMinOrd q wU wV Γ hΓ + S.aspectDivisor D i q + S.aspectDivisor (K' - D) i q
  obtain ⟨a₁, b₁, a₂, b₂, ha_ne, hb_ne, hΓ₁, hΓ₂, hmin₁, hmin₂⟩ :=
    exists_two_minimal_pairs p (fun a ↦ hwU_li.ne_zero a) hwU_pinj
      (fun b ↦ hwV_li.ne_zero b) hwV_pinj hΓ hsum0
  have hq₁ := tensorMinOrd_le q wU wV Γ hΓ hΓ₁
  have hq₂ := tensorMinOrd_le q wU wV Γ hΓ hΓ₂
  have hαβU₁ := S.vanishP_add_vanishQ_le hpq D i (hwU_li.ne_zero a₁) (hwU_mem a₁)
  have hαβU₂ := S.vanishP_add_vanishQ_le hpq D i (hwU_li.ne_zero a₂) (hwU_mem a₂)
  have hαβV₁ := S.vanishP_add_vanishQ_le hpq (K' - D) i (hwV_li.ne_zero b₁) (hwV_mem b₁)
  have hαβV₂ := S.vanishP_add_vanishQ_le hpq (K' - D) i (hwV_li.ne_zero b₂) (hwV_mem b₂)
  have hdeg_add : Divisor.degree D + Divisor.degree (K' - D) = 2 * (g : ℤ) - 2 := by
    rw [← map_add, add_sub_cancel, hdegK]
  have hnot_bothU : S.vanishP D i (wU a₁) + S.vanishQ D i (wU a₁) +
      (S.vanishP D i (wU a₂) + S.vanishQ D i (wU a₂)) ≤ 2 * Divisor.degree D - 1 := by
    by_contra hgt; push Not at hgt
    have ht₁ : S.vanishP D i (wU a₁) + S.vanishQ D i (wU a₁) = Divisor.degree D := by
      linarith [hαβU₁.2.2.1, hαβU₂.2.2.1]
    have ht₂ : S.vanishP D i (wU a₂) + S.vanishQ D i (wU a₂) = Divisor.degree D := by
      linarith [hαβU₁.2.2.1, hαβU₂.2.2.1]
    exact ha_ne (S.at_most_one_tight hpq hnontors D i (fun a ↦ hwU_li.ne_zero a)
      hwU_mem hwU_pinj ht₁ ht₂)
  have hnot_bothV : S.vanishP (K' - D) i (wV b₁) + S.vanishQ (K' - D) i (wV b₁) +
      (S.vanishP (K' - D) i (wV b₂) + S.vanishQ (K' - D) i (wV b₂)) ≤
      2 * Divisor.degree (K' - D) - 1 := by
    by_contra hgt; push Not at hgt
    have ht₁ : S.vanishP (K' - D) i (wV b₁) + S.vanishQ (K' - D) i (wV b₁) =
        Divisor.degree (K' - D) := by linarith [hαβV₁.2.2.1, hαβV₂.2.2.1]
    have ht₂ : S.vanishP (K' - D) i (wV b₂) + S.vanishQ (K' - D) i (wV b₂) =
        Divisor.degree (K' - D) := by linarith [hαβV₁.2.2.1, hαβV₂.2.2.1]
    exact hb_ne (S.at_most_one_tight hpq hnontors (K' - D) i (fun b ↦ hwV_li.ne_zero b)
      hwV_mem hwV_pinj ht₁ ht₂)
  have hS1_ge : mp + mq ≤
      (S.vanishP D i (wU a₁) + S.vanishQ D i (wU a₁)) +
      (S.vanishP (K' - D) i (wV b₁) + S.vanishQ (K' - D) i (wV b₁)) := by
    dsimp only [mp, mq]; rw [S.vanishP_def, S.vanishQ_def, S.vanishP_def, S.vanishQ_def]; linarith
  have hS2_ge : mp + mq ≤
      (S.vanishP D i (wU a₂) + S.vanishQ D i (wU a₂)) +
      (S.vanishP (K' - D) i (wV b₂) + S.vanishQ (K' - D) i (wV b₂)) := by
    dsimp only [mp, mq]; rw [S.vanishP_def, S.vanishQ_def, S.vanishP_def, S.vanishQ_def]; linarith
  have hsum_le3 : mp + mq ≤ 2 * (g : ℤ) - 3 := by linarith
  rcases lt_or_eq_of_le hmp_ge with hmp_gt | hmp_eq
  · linarith
  · by_contra hbad; push Not at hbad
    have hsum_eq3 : mp + mq = 2 * (g : ℤ) - 3 := by linarith
    have htight_cross : ∃ (aT bT : Fin r),
        S.vanishP D i (wU aT) + S.vanishQ D i (wU aT) = Divisor.degree D ∧
        S.vanishP (K' - D) i (wV bT) + S.vanishQ (K' - D) i (wV bT) =
          Divisor.degree (K' - D) ∧
        ((aT = a₁ ∧ bT = b₂) ∨ (aT = a₂ ∧ bT = b₁)) := by
      have hu1 := hαβU₁.2.2.1; have hu2 := hαβU₂.2.2.1
      have hv1 := hαβV₁.2.2.1; have hv2 := hαβV₂.2.2.1
      by_cases ha1 : S.vanishP D i (wU a₁) + S.vanishQ D i (wU a₁) = Divisor.degree D
      · exact ⟨a₁, b₂, ha1, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a₂, b₁, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨aT, bT, haT, hbT, hpair⟩ := htight_cross
    have hlinU := (S.vanishP_add_vanishQ_le hpq D i (hwU_li.ne_zero aT) (hwU_mem aT)).2.2.2 haT
    have hlinV :=
      (S.vanishP_add_vanishQ_le hpq (K' - D) i (hwV_li.ne_zero bT) (hwV_mem bT)).2.2.2 hbT
    have hlinK_sum : (Place.orderSystem hE).LinearlyEquivalent (S.aspectDivisor K' i)
        ((S.vanishP D i (wU aT) + S.vanishP (K' - D) i (wV bT)) • WeilDivisor.ofPoint p +
         (S.vanishQ D i (wU aT) + S.vanishQ (K' - D) i (wV bT)) • WeilDivisor.ofPoint q) := by
      have hadd_asp : S.aspectDivisor D i + S.aspectDivisor (K' - D) i = S.aspectDivisor K' i := by
        rw [← S.aspectDivisor_add D (K' - D) i, show D + (K' - D) = K' by abel]
      rw [← hadd_asp]
      have hsum_lin : (Place.orderSystem hE).LinearlyEquivalent
          (S.aspectDivisor D i + S.aspectDivisor (K' - D) i)
          ((S.vanishP D i (wU aT) • WeilDivisor.ofPoint p +
              S.vanishQ D i (wU aT) • WeilDivisor.ofPoint q) +
            (S.vanishP (K' - D) i (wV bT) • WeilDivisor.ofPoint p +
              S.vanishQ (K' - D) i (wV bT) • WeilDivisor.ofPoint q)) := by
        rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlinU hlinV ⊢
        have hsub : (S.aspectDivisor D i + S.aspectDivisor (K' - D) i) -
            ((S.vanishP D i (wU aT) • WeilDivisor.ofPoint p +
                S.vanishQ D i (wU aT) • WeilDivisor.ofPoint q) +
              (S.vanishP (K' - D) i (wV bT) • WeilDivisor.ofPoint p +
                S.vanishQ (K' - D) i (wV bT) • WeilDivisor.ofPoint q)) =
            (S.aspectDivisor D i - (S.vanishP D i (wU aT) • WeilDivisor.ofPoint p +
                S.vanishQ D i (wU aT) • WeilDivisor.ofPoint q)) +
            (S.aspectDivisor (K' - D) i - (S.vanishP (K' - D) i (wV bT) • WeilDivisor.ofPoint p +
                S.vanishQ (K' - D) i (wV bT) • WeilDivisor.ofPoint q)) := by abel
        rw [hsub]; exact (Place.orderSystem hE).principalSubgroup.add_mem hlinU hlinV
      have hrhs : (S.vanishP D i (wU aT) • WeilDivisor.ofPoint p +
            S.vanishQ D i (wU aT) • WeilDivisor.ofPoint q) +
          (S.vanishP (K' - D) i (wV bT) • WeilDivisor.ofPoint p +
            S.vanishQ (K' - D) i (wV bT) • WeilDivisor.ofPoint q) =
          (S.vanishP D i (wU aT) + S.vanishP (K' - D) i (wV bT)) • WeilDivisor.ofPoint p +
          (S.vanishQ D i (wU aT) + S.vanishQ (K' - D) i (wV bT)) • WeilDivisor.ofPoint q := by
        rw [add_smul, add_smul]; abel
      rwa [hrhs] at hsum_lin
    have hlin_cmp := hlinK_sum.symm.trans hK_asp
    let m : ℤ := S.vanishP D i (wU aT) + S.vanishP (K' - D) i (wV bT) - 2 * (i : ℤ)
    have hm_eq : m = 0 := by
      by_contra hm_ne
      have hqdiff : (2 * (g : ℤ) - 2 - 2 * (i : ℤ)) -
          (S.vanishQ D i (wU aT) + S.vanishQ (K' - D) i (wV bT)) = m := by
        dsimp only [m]; linarith
      have hsub : m • WeilDivisor.ofPoint p - m • WeilDivisor.ofPoint q =
          ((S.vanishP D i (wU aT) + S.vanishP (K' - D) i (wV bT)) • WeilDivisor.ofPoint p +
           (S.vanishQ D i (wU aT) + S.vanishQ (K' - D) i (wV bT)) • WeilDivisor.ofPoint q) -
          ((2 * (i : ℤ)) • WeilDivisor.ofPoint p +
           (2 * (g : ℤ) - 2 - 2 * (i : ℤ)) • WeilDivisor.ofPoint q) := by
        conv_lhs => arg 2; rw [← hqdiff]
        dsimp only [m]; rw [sub_smul, sub_smul]; abel
      refine hnontors m hm_ne ?_
      rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlin_cmp ⊢
      rwa [hsub]
    have hα_sum : S.vanishP D i (wU aT) + S.vanishP (K' - D) i (wV bT) = mp := by
      dsimp only [m] at hm_eq; linarith
    rcases hpair with ⟨haT_eq, hbT_eq⟩ | ⟨haT_eq, hbT_eq⟩
    · rw [haT_eq, hbT_eq] at hα_sum
      have hord_eq : p.ord (wV b₂) = p.ord (wV b₁) := by
        dsimp only [mp] at hα_sum; rw [S.vanishP_def, S.vanishP_def] at hα_sum; linarith
      exact hb_ne (hwV_pinj hord_eq).symm
    · rw [haT_eq, hbT_eq] at hα_sum
      have hord_eq : p.ord (wV b₁) = p.ord (wV b₂) := by
        dsimp only [mp] at hα_sum; rw [S.vanishP_def, S.vanishP_def] at hα_sum; linarith
      exact hb_ne (hwV_pinj hord_eq)

/-- Expanding `lead i (b a)` in terms of another `i`-adapted basis `b'` via `coeff 0` of the
transition matrix. -/
private theorem lead_expand_adapted (S : EllipticChainSpec hE p q e g hF)
    {U : Submodule (LaurentSeries K) F} {r : ℕ} (i : Fin g)
    (b b' : Module.Basis (Fin r) (LaurentSeries K) U)
    (hb_ord : ∀ a, S.ordT i (b a : F) = 0)
    (hb'_ord : ∀ a, S.ordT i (b' a : F) = 0)
    (hb'_li : LinearIndependent K (fun a ↦ S.lead i (b' a : F))) (a : Fin r) :
    S.lead i (b a : F) =
      ∑ a' : Fin r, (b'.repr (b a) a').coeff 0 • S.lead i (b' a' : F) := by
  have hnn : ∀ a', b'.repr (b a) a' ≠ 0 → 0 ≤ (b'.repr (b a) a').order := fun a' hne ↦ by
    have h := S.ordT_eq_inf_of_adapted hb'_ord hb'_li
      (fun h0 ↦ b.ne_zero a (Subtype.ext h0)) a' hne
    rwa [hb_ord a] at h
  have hx_eq : (b a : F) = ∑ a' : Fin r, b'.repr (b a) a' • (b' a' : F) := by
    have h1 := congrArg Subtype.val (b'.sum_repr (b a))
    rw [Submodule.coe_sum] at h1; exact h1.symm
  rw [S.lead_def, HahnSeries.leadingCoeff_eq, ← S.ordT_def, hb_ord a]
  rw [hx_eq, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  by_cases hda : b'.repr (b a) a' = 0
  · simp [hda]
  · have hne' : (b' a' : F) ≠ 0 := fun h0 ↦ b'.ne_zero a' (Subtype.ext h0)
    have hord_t : S.ordT i (b'.repr (b a) a' • (b' a' : F)) = (b'.repr (b a) a').order := by
      rw [S.ordT_smul i hda hne', hb'_ord a', add_zero]
    rcases lt_or_eq_of_le (hnn a' hda) with hlt | heq
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, zero_smul,
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [← S.ordT_def, hord_t]; exact hlt)]
    · conv_lhs =>
        rw [heq, ← hord_t, S.ordT_def, ← HahnSeries.leadingCoeff_eq, ← S.lead_def,
          S.lead_smul i hda, HahnSeries.leadingCoeff_eq, ← heq]
      rw [Algebra.smul_def]

/-- Component-level simultaneous `(p, q)`-adapted data `(wU, wV, Γ)` on component `i : Fin g`,
matching `tensorMinOrd` against any `i`-adapted `K⸨T⸩`-bases `(bU', bV')`. -/
private theorem exists_component_petri_data (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {D₁ D₂ : Divisor (LaurentSeries K) F}
    {U V : Submodule (LaurentSeries K) F}
    (hU_le : U ≤ riemannRochSpace D₁) (hV_le : V ≤ riemannRochSpace D₂)
    [FiniteDimensional (LaurentSeries K) U] [FiniteDimensional (LaurentSeries K) V]
    {r : ℕ} (hfinU : Module.finrank (LaurentSeries K) U = r)
    (hfinV : Module.finrank (LaurentSeries K) V = r)
    (gammaMat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → Fin r → Fin r → K)
    (hgamma_ne : ∀ bU bV, ∃ a b : Fin r, gammaMat bU bV a b ≠ 0)
    (i : Fin g)
    (hgamma_sum0 : ∀ bU bV, (∀ a, S.ordT i (bU a : F) = 0) → (∀ b, S.ordT i (bV b : F) = 0) →
      ∑ a : Fin r, ∑ b : Fin r,
        gammaMat bU bV a b • (S.lead i (bU a : F) * S.lead i (bV b : F)) = 0)
    (hgamma_ch : ∀ bU bU' bV bV',
      (∀ a, S.ordT i (bU a : F) = 0) → LinearIndependent K (fun a ↦ S.lead i (bU a : F)) →
      (∀ a, S.ordT i (bU' a : F) = 0) → LinearIndependent K (fun a ↦ S.lead i (bU' a : F)) →
      (∀ b, S.ordT i (bV b : F) = 0) → LinearIndependent K (fun b ↦ S.lead i (bV b : F)) →
      (∀ b, S.ordT i (bV' b : F) = 0) → LinearIndependent K (fun b ↦ S.lead i (bV' b : F)) →
      ∀ a' b', gammaMat bU' bV' a' b' =
        ∑ a : Fin r, ∑ b : Fin r,
          gammaMat bU bV a b * (bU'.repr (bU a) a').coeff 0 * (bV'.repr (bV b) b').coeff 0) :
    ∃ (wU wV : Fin r → E) (Γ : Fin r → Fin r → K) (hΓ : ∃ a b, Γ a b ≠ 0),
      LinearIndependent K wU ∧ LinearIndependent K wV ∧
      (∀ a, wU a ∈ riemannRochSpace (S.aspectDivisor D₁ i)) ∧
      (∀ b, wV b ∈ riemannRochSpace (S.aspectDivisor D₂ i)) ∧
      Function.Injective (fun a ↦ p.ord (wU a)) ∧
      Function.Injective (fun a ↦ q.ord (wU a)) ∧
      Function.Injective (fun b ↦ p.ord (wV b)) ∧
      Function.Injective (fun b ↦ q.ord (wV b)) ∧
      (∑ a : Fin r, ∑ b : Fin r, Γ a b • (wU a * wV b) = 0) ∧
      (∀ (bU' : Module.Basis (Fin r) (LaurentSeries K) U)
        (bV' : Module.Basis (Fin r) (LaurentSeries K) V),
        (∀ a, S.ordT i (bU' a : F) = 0) → LinearIndependent K (fun a ↦ S.lead i (bU' a : F)) →
        (∀ b, S.ordT i (bV' b : F) = 0) → LinearIndependent K (fun b ↦ S.lead i (bV' b : F)) →
        (Function.Injective (fun a ↦ p.ord (S.lead i (bU' a : F))) →
         Function.Injective (fun b ↦ p.ord (S.lead i (bV' b : F))) →
         tensorMinOrd p wU wV Γ hΓ =
           tensorMinOrd p (fun a ↦ S.lead i (bU' a : F)) (fun b ↦ S.lead i (bV' b : F))
             (gammaMat bU' bV') (hgamma_ne bU' bV')) ∧
        (Function.Injective (fun a ↦ q.ord (S.lead i (bU' a : F))) →
         Function.Injective (fun b ↦ q.ord (S.lead i (bV' b : F))) →
         tensorMinOrd q wU wV Γ hΓ =
           tensorMinOrd q (fun a ↦ S.lead i (bU' a : F)) (fun b ↦ S.lead i (bV' b : F))
             (gammaMat bU' bV') (hgamma_ne bU' bV'))) := by
  classical
  obtain ⟨bU1, hbU1_ord, hbU1_li⟩ := S.exists_adapted_basis_single U i
  obtain ⟨bV1, hbV1_ord, hbV1_li⟩ := S.exists_adapted_basis_single V i
  let bU := bU1.reindex (finCongr hfinU)
  let bV := bV1.reindex (finCongr hfinV)
  have hbU_ord : ∀ a, S.ordT i (bU a : F) = 0 := fun a ↦ by
    simpa [bU] using hbU1_ord ((finCongr hfinU).symm a)
  have hbV_ord : ∀ b, S.ordT i (bV b : F) = 0 := fun b ↦ by
    simpa [bV] using hbV1_ord ((finCongr hfinV).symm b)
  have hbU_li : LinearIndependent K (fun a ↦ S.lead i (bU a : F)) := by
    have : (fun a : Fin r ↦ S.lead i (bU a : F)) =
        (fun a ↦ S.lead i (bU1 a : F)) ∘ (finCongr hfinU).symm := funext fun a ↦ by simp [bU]
    rw [this]; exact hbU1_li.comp _ (finCongr hfinU).symm.injective
  have hbV_li : LinearIndependent K (fun b ↦ S.lead i (bV b : F)) := by
    have : (fun b : Fin r ↦ S.lead i (bV b : F)) =
        (fun b ↦ S.lead i (bV1 b : F)) ∘ (finCongr hfinV).symm := funext fun b ↦ by simp [bV]
    rw [this]; exact hbV1_li.comp _ (finCongr hfinV).symm.injective
  have hbU_mem : ∀ a, S.lead i (bU a : F) ∈ riemannRochSpace (S.aspectDivisor D₁ i) := fun a ↦
    S.lead_mem_aspectDivisor hpq (fun h0 ↦ bU.ne_zero a (Subtype.ext h0)) (hU_le (bU a).2) i
  have hbV_mem : ∀ b, S.lead i (bV b : F) ∈ riemannRochSpace (S.aspectDivisor D₂ i) := fun b ↦
    S.lead_mem_aspectDivisor hpq (fun h0 ↦ bV.ne_zero b (Subtype.ext h0)) (hV_le (bV b).2) i
  obtain ⟨wU, hwU_li, hwU_sp, hwU_pinj, hwU_qinj⟩ :=
    exists_simultaneous_pq_basis_E hE p q (S.aspectDivisor D₁ i)
      (fun a ↦ S.lead i (bU a : F)) hbU_li hbU_mem
  obtain ⟨wV, hwV_li, hwV_sp, hwV_pinj, hwV_qinj⟩ :=
    exists_simultaneous_pq_basis_E hE p q (S.aspectDivisor D₂ i)
      (fun b ↦ S.lead i (bV b : F)) hbV_li hbV_mem
  have hwU_mem : ∀ a, wU a ∈ riemannRochSpace (S.aspectDivisor D₁ i) := fun a ↦ by
    have hle : Submodule.span K (Set.range fun t ↦ S.lead i (bU t : F)) ≤
        riemannRochSpace (S.aspectDivisor D₁ i) :=
      Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hbU_mem t)
    exact hle (hwU_sp ▸ Submodule.subset_span ⟨a, rfl⟩)
  have hwV_mem : ∀ b, wV b ∈ riemannRochSpace (S.aspectDivisor D₂ i) := fun b ↦ by
    have hle : Submodule.span K (Set.range fun t ↦ S.lead i (bV t : F)) ≤
        riemannRochSpace (S.aspectDivisor D₂ i) :=
      Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hbV_mem t)
    exact hle (hwV_sp ▸ Submodule.subset_span ⟨b, rfl⟩)
  let Ui : Submodule K E := Submodule.span K (Set.range wU)
  let Vi : Submodule K E := Submodule.span K (Set.range wV)
  let bwU : Module.Basis (Fin r) K Ui := Module.Basis.span hwU_li
  let bwV : Module.Basis (Fin r) K Vi := Module.Basis.span hwV_li
  let blU : Module.Basis (Fin r) K Ui :=
    (Module.Basis.span hbU_li).map (LinearEquiv.ofEq _ _ hwU_sp.symm)
  let blV : Module.Basis (Fin r) K Vi :=
    (Module.Basis.span hbV_li).map (LinearEquiv.ofEq _ _ hwV_sp.symm)
  have hbwU_val : ∀ a', (bwU a' : E) = wU a' := fun a' ↦
    congrArg Subtype.val (Module.Basis.span_apply hwU_li a')
  have hbwV_val : ∀ b', (bwV b' : E) = wV b' := fun b' ↦
    congrArg Subtype.val (Module.Basis.span_apply hwV_li b')
  have hblU_val : ∀ a, (blU a : E) = S.lead i (bU a : F) := fun a ↦ by
    simp [blU, Module.Basis.span_apply]
  have hblV_val : ∀ b, (blV b : E) = S.lead i (bV b : F) := fun b ↦ by
    simp [blV, Module.Basis.span_apply]
  let PU : Fin r → Fin r → K := fun a a' ↦ bwU.repr (blU a) a'
  let PV : Fin r → Fin r → K := fun b b' ↦ bwV.repr (blV b) b'
  let QU : Fin r → Fin r → K := fun a' a ↦ blU.repr (bwU a') a
  let QV : Fin r → Fin r → K := fun b' b ↦ blV.repr (bwV b') b
  let Γ : Fin r → Fin r → K := fun a' b' ↦
    ∑ a : Fin r, ∑ b : Fin r, gammaMat bU bV a b * PU a a' * PV b b'
  have hPU_exp : ∀ a, S.lead i (bU a : F) = ∑ a' : Fin r, PU a a' • wU a' := fun a ↦ by
    have h1 := congrArg Subtype.val (bwU.sum_repr (blU a))
    rw [Submodule.coe_sum, hblU_val a] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun a' _ ↦ by rw [SetLike.val_smul, hbwU_val]
  have hPV_exp : ∀ b, S.lead i (bV b : F) = ∑ b' : Fin r, PV b b' • wV b' := fun b ↦ by
    have h1 := congrArg Subtype.val (bwV.sum_repr (blV b))
    rw [Submodule.coe_sum, hblV_val b] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun b' _ ↦ by rw [SetLike.val_smul, hbwV_val]
  have hQU_exp : ∀ a', wU a' = ∑ a : Fin r, QU a' a • S.lead i (bU a : F) := fun a' ↦ by
    have h1 := congrArg Subtype.val (blU.sum_repr (bwU a'))
    rw [Submodule.coe_sum, hbwU_val a'] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun a _ ↦ by rw [SetLike.val_smul, hblU_val]
  have hQV_exp : ∀ b', wV b' = ∑ b : Fin r, QV b' b • S.lead i (bV b : F) := fun b' ↦ by
    have h1 := congrArg Subtype.val (blV.sum_repr (bwV b'))
    rw [Submodule.coe_sum, hbwV_val b'] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun b _ ↦ by rw [SetLike.val_smul, hblV_val]
  have hPQ_U : ∀ a t, ∑ a' : Fin r, PU a a' * QU a' t = if a = t then 1 else 0 := fun a t ↦ by
    have h1 := basis_repr_change bwU blU (blU a) t
    rw [blU.repr_self, Finsupp.single_apply] at h1; exact h1.symm
  have hPQ_V : ∀ b t, ∑ b' : Fin r, PV b b' * QV b' t = if b = t then 1 else 0 := fun b t ↦ by
    have h1 := basis_repr_change bwV blV (blV b) t
    rw [blV.repr_self, Finsupp.single_apply] at h1; exact h1.symm
  have hΓ_back : ∀ a b, gammaMat bU bV a b =
      ∑ a' : Fin r, ∑ b' : Fin r, Γ a' b' * QU a' a * QV b' b := fun a b ↦ by
    dsimp only [Γ]
    rw [sum4_bilin_conj (gammaMat bU bV) PU PV QU QV a b]
    simp [hPQ_U, hPQ_V]
  have hΓ_ne : ∃ a' b', Γ a' b' ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨a, b, hab⟩ := hgamma_ne bU bV
    rw [hΓ_back a b] at hab
    exact hab (Finset.sum_eq_zero fun a' _ ↦
      Finset.sum_eq_zero fun b' _ ↦ by rw [h0 a' b']; ring)
  have hΓ_sum0 : ∑ a' : Fin r, ∑ b' : Fin r, Γ a' b' • (wU a' * wV b') = 0 := by
    dsimp only [Γ]
    rw [sum4_bilin_eval (gammaMat bU bV) PU PV wU wV]
    simp_rw [← hPU_exp, ← hPV_exp]
    exact hgamma_sum0 bU bV hbU_ord hbV_ord
  refine ⟨wU, wV, Γ, hΓ_ne, hwU_li, hwV_li, hwU_mem, hwV_mem, hwU_pinj, hwU_qinj,
    hwV_pinj, hwV_qinj, hΓ_sum0, ?_⟩
  intro bU' bV' hbU'_ord hbU'_li hbV'_ord hbV'_li
  let A1 : Fin r → Fin r → K := fun a a'' ↦ (bU'.repr (bU a) a'').coeff 0
  let B1 : Fin r → Fin r → K := fun b b'' ↦ (bV'.repr (bV b) b'').coeff 0
  let A2 : Fin r → Fin r → K := fun a'' a ↦ (bU.repr (bU' a'') a).coeff 0
  let B2 : Fin r → Fin r → K := fun b'' b ↦ (bV.repr (bV' b'') b).coeff 0
  let M1U : Fin r → Fin r → K := fun a' a'' ↦ ∑ a : Fin r, QU a' a * A1 a a''
  let M1V : Fin r → Fin r → K := fun b' b'' ↦ ∑ b : Fin r, QV b' b * B1 b b''
  let M2U : Fin r → Fin r → K := fun a'' a' ↦ ∑ a : Fin r, A2 a'' a * PU a a'
  let M2V : Fin r → Fin r → K := fun b'' b' ↦ ∑ b : Fin r, B2 b'' b * PV b b'
  have hM1U_exp : ∀ a', wU a' = ∑ a'' : Fin r, M1U a' a'' • S.lead i (bU' a'' : F) := fun a' ↦ by
    rw [hQU_exp a']
    have hU := fun a ↦ S.lead_expand_adapted i bU bU' hbU_ord hbU'_ord hbU'_li a
    simp_rw [hU, Finset.smul_sum, M1U, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a'' _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul]
  have hM1V_exp : ∀ b', wV b' = ∑ b'' : Fin r, M1V b' b'' • S.lead i (bV' b'' : F) := fun b' ↦ by
    rw [hQV_exp b']
    have hV := fun b ↦ S.lead_expand_adapted i bV bV' hbV_ord hbV'_ord hbV'_li b
    simp_rw [hV, Finset.smul_sum, M1V, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b'' _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul]
  have hM2U_exp : ∀ a'', S.lead i (bU' a'' : F) = ∑ a' : Fin r, M2U a'' a' • wU a' := fun a'' ↦ by
    rw [S.lead_expand_adapted i bU' bU hbU'_ord hbU_ord hbU_li a'']
    simp_rw [hPU_exp, Finset.smul_sum, M2U, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul]
  have hM2V_exp : ∀ b'', S.lead i (bV' b'' : F) = ∑ b' : Fin r, M2V b'' b' • wV b' := fun b'' ↦ by
    rw [S.lead_expand_adapted i bV' bV hbV'_ord hbV_ord hbV_li b'']
    simp_rw [hPV_exp, Finset.smul_sum, M2V, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul]
  have hΓ_to' : ∀ a'' b'', gammaMat bU' bV' a'' b'' =
      ∑ a' : Fin r, ∑ b' : Fin r, Γ a' b' * M1U a' a'' * M1V b' b'' := fun a'' b'' ↦ by
    rw [hgamma_ch bU bU' bV bV' hbU_ord hbU_li hbU'_ord hbU'_li hbV_ord hbV_li hbV'_ord hbV'_li]
    simp_rw [hΓ_back]
    exact sum4_bilin_conj Γ QU QV A1 B1 a'' b''
  have hΓ_from' : ∀ a' b', Γ a' b' =
      ∑ a'' : Fin r, ∑ b'' : Fin r, gammaMat bU' bV' a'' b'' * M2U a'' a' * M2V b'' b' :=
    fun a' b' ↦ by
      dsimp only [Γ]
      simp_rw [hgamma_ch bU' bU bV' bV hbU'_ord hbU'_li hbU_ord hbU_li
        hbV'_ord hbV'_li hbV_ord hbV_li]
      exact sum4_bilin_conj (gammaMat bU' bV') A2 B2 PU PV a' b'
  constructor
  · intro hpinjU hpinjV
    exact le_antisymm
      (tensorMinOrd_le_of_change p (fun a ↦ hbU'_li.ne_zero a) hpinjU
        (fun b ↦ hbV'_li.ne_zero b) hpinjV hM1U_exp hM1V_exp hΓ_ne (hgamma_ne bU' bV') hΓ_to')
      (tensorMinOrd_le_of_change p (fun a ↦ hwU_li.ne_zero a) hwU_pinj
        (fun b ↦ hwV_li.ne_zero b) hwV_pinj hM2U_exp hM2V_exp (hgamma_ne bU' bV') hΓ_ne hΓ_from')
  · intro hqinjU hqinjV
    exact le_antisymm
      (tensorMinOrd_le_of_change q (fun a ↦ hbU'_li.ne_zero a) hqinjU
        (fun b ↦ hbV'_li.ne_zero b) hqinjV hM1U_exp hM1V_exp hΓ_ne (hgamma_ne bU' bV') hΓ_to')
      (tensorMinOrd_le_of_change q (fun a ↦ hwU_li.ne_zero a) hwU_qinj
        (fun b ↦ hwV_li.ne_zero b) hwV_qinj hM2U_exp hM2V_exp (hgamma_ne bU' bV') hΓ_ne hΓ_from')

/-- Crossing inequality `2 * g - 2 ≤ mq k0 + mp k1` across node `k` (`k + 1 < g`). -/
private theorem petri_crossing_step (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    {K' D : Divisor (LaurentSeries K) F} (hdegK : Divisor.degree K' = 2 * (g : ℤ) - 2)
    {U V : Submodule (LaurentSeries K) F}
    (hU_le : U ≤ riemannRochSpace D) (hV_le : V ≤ riemannRochSpace (K' - D))
    [FiniteDimensional (LaurentSeries K) U] [FiniteDimensional (LaurentSeries K) V]
    {r : ℕ} (hfinU : Module.finrank (LaurentSeries K) U = r)
    (hfinV : Module.finrank (LaurentSeries K) V = r)
    (uU : Fin r → U) (vV : Fin r → V)
    (Cmat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → Fin r → Fin r → LaurentSeries K)
    (hCmat_def : ∀ bU bV a b, Cmat bU bV a b = ∑ t : Fin r, bU.repr (uU t) a * bV.repr (vV t) b)
    (nuMat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → ℤ)
    (hnu_le : ∀ bU bV a b, Cmat bU bV a b ≠ 0 → nuMat bU bV ≤ (Cmat bU bV a b).order)
    (gammaMat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → Fin r → Fin r → K)
    (hgamma_def : ∀ bU bV a b, gammaMat bU bV a b = (Cmat bU bV a b).coeff (nuMat bU bV))
    (hgamma_ne : ∀ bU bV, ∃ a b : Fin r, gammaMat bU bV a b ≠ 0)
    (k : ℕ) (hk : k + 1 < g) {mq0 mp1 : ℤ}
    (hmq_match : ∀ (bU : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV : Module.Basis (Fin r) (LaurentSeries K) V),
      (∀ a, S.ordT ⟨k, Nat.lt_of_succ_lt hk⟩ (bU a : F) = 0) →
      LinearIndependent K (fun a ↦ S.lead ⟨k, Nat.lt_of_succ_lt hk⟩ (bU a : F)) →
      (∀ b, S.ordT ⟨k, Nat.lt_of_succ_lt hk⟩ (bV b : F) = 0) →
      LinearIndependent K (fun b ↦ S.lead ⟨k, Nat.lt_of_succ_lt hk⟩ (bV b : F)) →
      Function.Injective (fun a ↦ q.ord (S.lead ⟨k, Nat.lt_of_succ_lt hk⟩ (bU a : F))) →
      Function.Injective (fun b ↦ q.ord (S.lead ⟨k, Nat.lt_of_succ_lt hk⟩ (bV b : F))) →
      mq0 = tensorMinOrd q (fun a ↦ S.lead ⟨k, Nat.lt_of_succ_lt hk⟩ (bU a : F))
        (fun b ↦ S.lead ⟨k, Nat.lt_of_succ_lt hk⟩ (bV b : F))
        (gammaMat bU bV) (hgamma_ne bU bV) +
        S.aspectDivisor D ⟨k, Nat.lt_of_succ_lt hk⟩ q +
        S.aspectDivisor (K' - D) ⟨k, Nat.lt_of_succ_lt hk⟩ q)
    (hmp_match : ∀ (bU' : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV' : Module.Basis (Fin r) (LaurentSeries K) V),
      (∀ a, S.ordT ⟨k + 1, hk⟩ (bU' a : F) = 0) →
      LinearIndependent K (fun a ↦ S.lead ⟨k + 1, hk⟩ (bU' a : F)) →
      (∀ b, S.ordT ⟨k + 1, hk⟩ (bV' b : F) = 0) →
      LinearIndependent K (fun b ↦ S.lead ⟨k + 1, hk⟩ (bV' b : F)) →
      Function.Injective (fun a ↦ p.ord (S.lead ⟨k + 1, hk⟩ (bU' a : F))) →
      Function.Injective (fun b ↦ p.ord (S.lead ⟨k + 1, hk⟩ (bV' b : F))) →
      mp1 = tensorMinOrd p (fun a ↦ S.lead ⟨k + 1, hk⟩ (bU' a : F))
        (fun b ↦ S.lead ⟨k + 1, hk⟩ (bV' b : F))
        (gammaMat bU' bV') (hgamma_ne bU' bV') +
        S.aspectDivisor D ⟨k + 1, hk⟩ p + S.aspectDivisor (K' - D) ⟨k + 1, hk⟩ p) :
    2 * (g : ℤ) - 2 ≤ mq0 + mp1 := by
  let k0 : Fin g := ⟨k, Nat.lt_of_succ_lt hk⟩
  let k1 : Fin g := ⟨k + 1, hk⟩
  obtain ⟨bU1, hbU1_o0, hbU1_l0, hbU1_l1, hbU1_q0, hbU1_p1⟩ :=
    S.exists_crossing_adapted_basis hpq D U hU_le k0 k1
  obtain ⟨bV1, hbV1_o0, hbV1_l0, hbV1_l1, hbV1_q0, hbV1_p1⟩ :=
    S.exists_crossing_adapted_basis hpq (K' - D) V hV_le k0 k1
  let bU := bU1.reindex (finCongr hfinU)
  let bV := bV1.reindex (finCongr hfinV)
  have hbU_o0 : ∀ a, S.ordT k0 (bU a : F) = 0 := fun a ↦ by
    simpa [bU] using hbU1_o0 ((finCongr hfinU).symm a)
  have hbV_o0 : ∀ b, S.ordT k0 (bV b : F) = 0 := fun b ↦ by
    simpa [bV] using hbV1_o0 ((finCongr hfinV).symm b)
  have hbU_l0 : LinearIndependent K (fun a ↦ S.lead k0 (bU a : F)) := by
    have : (fun a : Fin r ↦ S.lead k0 (bU a : F)) =
        (fun a ↦ S.lead k0 (bU1 a : F)) ∘ (finCongr hfinU).symm := funext fun a ↦ by simp [bU]
    rw [this]; exact hbU1_l0.comp _ (finCongr hfinU).symm.injective
  have hbV_l0 : LinearIndependent K (fun b ↦ S.lead k0 (bV b : F)) := by
    have : (fun b : Fin r ↦ S.lead k0 (bV b : F)) =
        (fun b ↦ S.lead k0 (bV1 b : F)) ∘ (finCongr hfinV).symm := funext fun b ↦ by simp [bV]
    rw [this]; exact hbV1_l0.comp _ (finCongr hfinV).symm.injective
  have hbU_l1 : LinearIndependent K (fun a ↦ S.lead k1 (bU a : F)) := by
    have : (fun a : Fin r ↦ S.lead k1 (bU a : F)) =
        (fun a ↦ S.lead k1 (bU1 a : F)) ∘ (finCongr hfinU).symm := funext fun a ↦ by simp [bU]
    rw [this]; exact hbU1_l1.comp _ (finCongr hfinU).symm.injective
  have hbV_l1 : LinearIndependent K (fun b ↦ S.lead k1 (bV b : F)) := by
    have : (fun b : Fin r ↦ S.lead k1 (bV b : F)) =
        (fun b ↦ S.lead k1 (bV1 b : F)) ∘ (finCongr hfinV).symm := funext fun b ↦ by simp [bV]
    rw [this]; exact hbV1_l1.comp _ (finCongr hfinV).symm.injective
  have hbU_q0 : Function.Injective (fun a ↦ q.ord (S.lead k0 (bU a : F))) := by
    have : (fun a : Fin r ↦ q.ord (S.lead k0 (bU a : F))) =
        (fun a ↦ q.ord (S.lead k0 (bU1 a : F))) ∘ (finCongr hfinU).symm :=
      funext fun a ↦ by simp [bU]
    rw [this]; exact hbU1_q0.comp (finCongr hfinU).symm.injective
  have hbV_q0 : Function.Injective (fun b ↦ q.ord (S.lead k0 (bV b : F))) := by
    have : (fun b : Fin r ↦ q.ord (S.lead k0 (bV b : F))) =
        (fun b ↦ q.ord (S.lead k0 (bV1 b : F))) ∘ (finCongr hfinV).symm :=
      funext fun b ↦ by simp [bV]
    rw [this]; exact hbV1_q0.comp (finCongr hfinV).symm.injective
  have hbU_p1 : Function.Injective (fun a ↦ p.ord (S.lead k1 (bU a : F))) := by
    have : (fun a : Fin r ↦ p.ord (S.lead k1 (bU a : F))) =
        (fun a ↦ p.ord (S.lead k1 (bU1 a : F))) ∘ (finCongr hfinU).symm :=
      funext fun a ↦ by simp [bU]
    rw [this]; exact hbU1_p1.comp (finCongr hfinU).symm.injective
  have hbV_p1 : Function.Injective (fun b ↦ p.ord (S.lead k1 (bV b : F))) := by
    have : (fun b : Fin r ↦ p.ord (S.lead k1 (bV b : F))) =
        (fun b ↦ p.ord (S.lead k1 (bV1 b : F))) ∘ (finCongr hfinV).symm :=
      funext fun b ↦ by simp [bV]
    rw [this]; exact hbV1_p1.comp (finCongr hfinV).symm.injective
  let sU : Fin r → ℤ := fun a ↦ S.ordT k1 (bU a : F)
  let tV : Fin r → ℤ := fun b ↦ S.ordT k1 (bV b : F)
  let uUnit : Fin r → (LaurentSeries K)ˣ := fun a ↦
    Units.mk0 (HahnSeries.single (-sU a) (1 : K)) (by simp)
  let vUnit : Fin r → (LaurentSeries K)ˣ := fun b ↦
    Units.mk0 (HahnSeries.single (-tV b) (1 : K)) (by simp)
  let bU' : Module.Basis (Fin r) (LaurentSeries K) U := bU.unitsSMul uUnit
  let bV' : Module.Basis (Fin r) (LaurentSeries K) V := bV.unitsSMul vUnit
  have hbU'_val : ∀ a, (bU' a : F) = HahnSeries.single (-sU a) (1 : K) • (bU a : F) := fun a ↦ by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, SetLike.val_smul]; rfl
  have hbV'_val : ∀ b, (bV' b : F) = HahnSeries.single (-tV b) (1 : K) • (bV b : F) := fun b ↦ by
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, SetLike.val_smul]; rfl
  have hbU'_o1 : ∀ a, S.ordT k1 (bU' a : F) = 0 := fun a ↦ by
    rw [hbU'_val a, S.ordT_smul k1 (by simp) (fun h0 ↦ bU.ne_zero a (Subtype.ext h0)),
      HahnSeries.order_single one_ne_zero]; dsimp only [sU]; omega
  have hbV'_o1 : ∀ b, S.ordT k1 (bV' b : F) = 0 := fun b ↦ by
    rw [hbV'_val b, S.ordT_smul k1 (by simp) (fun h0 ↦ bV.ne_zero b (Subtype.ext h0)),
      HahnSeries.order_single one_ne_zero]; dsimp only [tV]; omega
  have hlc_single : ∀ (n : ℤ), (HahnSeries.single n (1 : K)).leadingCoeff = 1 := fun n ↦ by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single one_ne_zero,
      HahnSeries.coeff_single_same]
  have hbU'_lead1 : ∀ a, S.lead k1 (bU' a : F) = S.lead k1 (bU a : F) := fun a ↦ by
    rw [hbU'_val a, S.lead_smul k1 (by simp), hlc_single, map_one, one_mul]
  have hbV'_lead1 : ∀ b, S.lead k1 (bV' b : F) = S.lead k1 (bV b : F) := fun b ↦ by
    rw [hbV'_val b, S.lead_smul k1 (by simp), hlc_single, map_one, one_mul]
  have hbU'_l1 : LinearIndependent K (fun a ↦ S.lead k1 (bU' a : F)) := by
    simpa only [hbU'_lead1] using hbU_l1
  have hbV'_l1 : LinearIndependent K (fun b ↦ S.lead k1 (bV' b : F)) := by
    simpa only [hbV'_lead1] using hbV_l1
  have hbU'_p1 : Function.Injective (fun a ↦ p.ord (S.lead k1 (bU' a : F))) := by
    simpa only [hbU'_lead1] using hbU_p1
  have hbV'_p1 : Function.Injective (fun b ↦ p.ord (S.lead k1 (bV' b : F))) := by
    simpa only [hbV'_lead1] using hbV_p1
  have hCmat_diag : ∀ a b,
      Cmat bU' bV' a b = HahnSeries.single (sU a + tV b) (1 : K) * Cmat bU bV a b := by
    intro a b
    have hreU' : ∀ t : Fin r, bU'.repr (uU t) a =
        HahnSeries.single (sU a) (1 : K) * bU.repr (uU t) a := fun t ↦ by
      rw [basis_unitsSMul_repr bU uUnit (uU t) a]
      congr 1
      have hmul : HahnSeries.single (-sU a) (1 : K) * HahnSeries.single (sU a) (1 : K) = 1 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
      exact inv_eq_of_mul_eq_one_right hmul
    have hreV' : ∀ t : Fin r, bV'.repr (vV t) b =
        HahnSeries.single (tV b) (1 : K) * bV.repr (vV t) b := fun t ↦ by
      rw [basis_unitsSMul_repr bV vUnit (vV t) b]
      congr 1
      have hmul : HahnSeries.single (-tV b) (1 : K) * HahnSeries.single (tV b) (1 : K) = 1 := by
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]; rfl
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hCmat_def bU' bV' a b, hCmat_def bU bV a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hreU' t, hreV' t]
    have hs_mul : HahnSeries.single (sU a) (1 : K) * HahnSeries.single (tV b) (1 : K) =
        HahnSeries.single (sU a + tV b) (1 : K) := by
      rw [HahnSeries.single_mul_single, mul_one]
    rw [← hs_mul]; ring
  have hmq_eq := hmq_match bU bV hbU_o0 hbU_l0 hbV_o0 hbV_l0 hbU_q0 hbV_q0
  have hmp_eq := hmp_match bU' bV' hbU'_o1 hbU'_l1 hbV'_o1 hbV'_l1 hbU'_p1 hbV'_p1
  obtain ⟨a₁, b₁, hΓ₁, hmin₁⟩ := exists_eq_tensorMinOrd q
    (fun a ↦ S.lead k0 (bU a : F)) (fun b ↦ S.lead k0 (bV b : F))
    (gammaMat bU bV) (hgamma_ne bU bV)
  obtain ⟨a₂, b₂, hΓ₂, hmin₂⟩ := exists_eq_tensorMinOrd p
    (fun a ↦ S.lead k1 (bU' a : F)) (fun b ↦ S.lead k1 (bV' b : F))
    (gammaMat bU' bV') (hgamma_ne bU' bV')
  have hC1_ne : Cmat bU bV a₁ b₁ ≠ 0 := fun h0 ↦ hΓ₁ (by rw [hgamma_def, h0, HahnSeries.coeff_zero])
  have hC1_ord : (Cmat bU bV a₁ b₁).order = nuMat bU bV :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hgamma_def bU bV a₁ b₁ ▸ hΓ₁))
      (hnu_le bU bV a₁ b₁ hC1_ne)
  have hC2'_ne : Cmat bU' bV' a₂ b₂ ≠ 0 := fun h0 ↦
    hΓ₂ (by rw [hgamma_def, h0, HahnSeries.coeff_zero])
  have hC2'_ord : (Cmat bU' bV' a₂ b₂).order = nuMat bU' bV' :=
    le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (hgamma_def bU' bV' a₂ b₂ ▸ hΓ₂))
      (hnu_le bU' bV' a₂ b₂ hC2'_ne)
  have hC2_ne : Cmat bU bV a₂ b₂ ≠ 0 := fun h0 ↦ hC2'_ne (by rw [hCmat_diag, h0, mul_zero])
  have hC1'_ne : Cmat bU' bV' a₁ b₁ ≠ 0 := by
    rw [hCmat_diag]; exact mul_ne_zero (by simp) hC1_ne
  have hord2' : (Cmat bU' bV' a₂ b₂).order = sU a₂ + tV b₂ + (Cmat bU bV a₂ b₂).order := by
    rw [hCmat_diag, HahnSeries.order_mul (by simp) hC2_ne, HahnSeries.order_single one_ne_zero]
  have hord1' : (Cmat bU' bV' a₁ b₁).order = sU a₁ + tV b₁ + (Cmat bU bV a₁ b₁).order := by
    rw [hCmat_diag, HahnSeries.order_mul (by simp) hC1_ne, HahnSeries.order_single one_ne_zero]
  have hst_le : sU a₂ + tV b₂ ≤ sU a₁ + tV b₁ := by
    have h1 := hnu_le bU' bV' a₁ b₁ hC1'_ne
    have h2 := hnu_le bU bV a₂ b₂ hC2_ne
    omega
  have hloU := S.slope_lower_bound hpq (fun h0 ↦ bU.ne_zero a₂ (Subtype.ext h0))
    (hU_le (bU a₂).2) k hk
  have hloV := S.slope_lower_bound hpq (fun h0 ↦ bV.ne_zero b₂ (Subtype.ext h0))
    (hV_le (bV b₂).2) k hk
  have hhiU := S.slope_upper_bound hpq (fun h0 ↦ bU.ne_zero a₁ (Subtype.ext h0))
    (hU_le (bU a₁).2) k hk
  have hhiV := S.slope_upper_bound hpq (fun h0 ↦ bV.ne_zero b₁ (Subtype.ext h0))
    (hV_le (bV b₁).2) k hk
  have hepos : (0 : ℚ) < (e : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by have := S.he; omega)
  have hdeg_add : Divisor.degree D + Divisor.degree (K' - D) = 2 * (g : ℤ) - 2 := by
    rw [← map_add, add_sub_cancel, hdegK]
  have hmq_val : mq0 = S.vanishQ D k0 (S.lead k0 (bU a₁ : F)) +
      S.vanishQ (K' - D) k0 (S.lead k0 (bV b₁ : F)) := by
    rw [hmq_eq, ← hmin₁, S.vanishQ_def, S.vanishQ_def]; ring
  have hmp_val : mp1 = S.vanishP D k1 (S.lead k1 (bU a₂ : F)) +
      S.vanishP (K' - D) k1 (S.lead k1 (bV b₂ : F)) := by
    rw [hmp_eq, ← hmin₂, hbU'_lead1 a₂, hbV'_lead1 b₂, S.vanishP_def, S.vanishP_def]; ring
  have hq_ineq : ((2 * (g : ℤ) - 2 : ℤ) : ℚ) ≤ ((mq0 + mp1 : ℤ) : ℚ) := by
    have hst_q : ((sU a₂ + tV b₂ : ℤ) : ℚ) ≤ ((sU a₁ + tV b₁ : ℤ) : ℚ) := by exact_mod_cast hst_le
    have hdeg_q : ((Divisor.degree D + Divisor.degree (K' - D) : ℤ) : ℚ) =
        ((2 * (g : ℤ) - 2 : ℤ) : ℚ) := by exact_mod_cast hdeg_add
    have hmq_q : ((mq0 : ℤ) : ℚ) =
        ((S.vanishQ D k0 (S.lead k0 (bU a₁ : F)) +
          S.vanishQ (K' - D) k0 (S.lead k0 (bV b₁ : F)) : ℤ) : ℚ) := by exact_mod_cast hmq_val
    have hmp_q : ((mp1 : ℤ) : ℚ) =
        ((S.vanishP D k1 (S.lead k1 (bU a₂ : F)) +
          S.vanishP (K' - D) k1 (S.lead k1 (bV b₂ : F)) : ℤ) : ℚ) := by exact_mod_cast hmp_val
    dsimp only [sU, tV] at hst_q
    have ho0_a1 : S.ordT ⟨k, by omega⟩ (bU a₁ : F) = 0 := hbU_o0 a₁
    have ho0_b1 : S.ordT ⟨k, by omega⟩ (bV b₁ : F) = 0 := hbV_o0 b₁
    have ho0_a2 : S.ordT ⟨k, by omega⟩ (bU a₂ : F) = 0 := hbU_o0 a₂
    have ho0_b2 : S.ordT ⟨k, by omega⟩ (bV b₂ : F) = 0 := hbV_o0 b₂
    rw [ho0_a2] at hloU; rw [ho0_b2] at hloV; rw [ho0_a1] at hhiU; rw [ho0_b1] at hhiV
    push_cast at hloU hloV hhiU hhiV hst_q hdeg_q hmq_q hmp_q ⊢
    nlinarith
  exact_mod_cast hq_ineq

/-- **Gieseker--Petri Injectivity on an Elliptic Chain**:
for any `EllipticChainSpec` of genus `g ≥ 1` with `p ≠ q` and `p - q` non-torsion on `E`,
every canonical (Riemann--Roch) divisor `K'` and every divisor `D` of `F` have injective Petri
multiplication map `TauCeti.Divisor.petriMap D K'`. -/
theorem ellipticChain_petri_injective (S : EllipticChainSpec hE p q e g hF)
    (hg : 1 ≤ g) (hpq : p ≠ q)
    (hnontors : ∀ m : ℤ, m ≠ 0 →
      ¬ (Place.orderSystem hE).LinearlyEquivalent
          (m • WeilDivisor.ofPoint p) (m • WeilDivisor.ofPoint q))
    (K' : Divisor (LaurentSeries K) F) (hK : K'.IsRiemannRochDivisor g)
    (D : Divisor (LaurentSeries K) F) :
    Function.Injective (Divisor.petriMap D K') := by
  classical
  have hex : IsIntegrallyClosedIn (LaurentSeries K) F := S.isIntegrallyClosedIn hg
  have hdegK : Divisor.degree K' = 2 * (g : ℤ) - 2 := hK.degree_eq hF hex
  have hK_asp := S.canonical_aspect_linearEquiv hg hpq hnontors K' hK
  rw [injective_iff_map_eq_zero]
  intro z hz0
  by_contra hz_ne
  obtain ⟨r, hr1, u, v, hu_li, hv_li, rfl⟩ := exists_li_tensor_repr hz_ne
  have hsum0 : ∑ t : Fin r, (u t : F) * (v t : F) = 0 := by
    have hcoe : ((Divisor.petriMap D K' (∑ t : Fin r, u t ⊗ₜ[LaurentSeries K] v t) :
        ↥(riemannRochSpace K')) : F) = 0 := by rw [hz0]; rfl
    simpa [map_sum, Divisor.petriMap_tmul] using hcoe
  let U : Submodule (LaurentSeries K) F :=
    Submodule.span (LaurentSeries K) (Set.range fun t ↦ (u t : F))
  let V : Submodule (LaurentSeries K) F :=
    Submodule.span (LaurentSeries K) (Set.range fun t ↦ (v t : F))
  have hU_le : U ≤ riemannRochSpace D :=
    Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact (u t).2)
  have hV_le : V ≤ riemannRochSpace (K' - D) :=
    Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact (v t).2)
  have huF_li : LinearIndependent (LaurentSeries K) (fun t : Fin r ↦ (u t : F)) :=
    hu_li.map' (riemannRochSpace D).subtype (Submodule.ker_subtype _)
  have hvF_li : LinearIndependent (LaurentSeries K) (fun t : Fin r ↦ (v t : F)) :=
    hv_li.map' (riemannRochSpace (K' - D)).subtype (Submodule.ker_subtype _)
  have : FiniteDimensional (LaurentSeries K) U :=
    FiniteDimensional.span_of_finite (LaurentSeries K) (Set.finite_range _)
  have : FiniteDimensional (LaurentSeries K) V :=
    FiniteDimensional.span_of_finite (LaurentSeries K) (Set.finite_range _)
  have hfinU : Module.finrank (LaurentSeries K) U = r := by
    rw [finrank_span_eq_card huF_li, Fintype.card_fin]
  have hfinV : Module.finrank (LaurentSeries K) V = r := by
    rw [finrank_span_eq_card hvF_li, Fintype.card_fin]
  let uU : Fin r → U := fun t ↦ ⟨(u t : F), Submodule.subset_span ⟨t, rfl⟩⟩
  let vV : Fin r → V := fun t ↦ ⟨(v t : F), Submodule.subset_span ⟨t, rfl⟩⟩
  let bU0 : Module.Basis (Fin r) (LaurentSeries K) U := Module.Basis.span huF_li
  let bV0 : Module.Basis (Fin r) (LaurentSeries K) V := Module.Basis.span hvF_li
  have hbU0_eq : ∀ t : Fin r, bU0 t = uU t := fun t ↦
    Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply huF_li t))
  have hbV0_eq : ∀ t : Fin r, bV0 t = vV t := fun t ↦
    Subtype.ext (congrArg Subtype.val (Module.Basis.span_apply hvF_li t))
  let Cmat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → Fin r → Fin r → LaurentSeries K :=
    fun bU bV a b ↦ ∑ t : Fin r, bU.repr (uU t) a * bV.repr (vV t) b
  have hCmat_change : ∀ (bU bU' : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV bV' : Module.Basis (Fin r) (LaurentSeries K) V) (a' b' : Fin r),
      Cmat bU' bV' a' b' = ∑ a : Fin r, ∑ b : Fin r,
        Cmat bU bV a b * bU'.repr (bU a) a' * bV'.repr (bV b) b' := by
    intro bU bU' bV bV' a' b'
    have hUexp := fun t ↦ basis_repr_change bU bU' (uU t) a'
    have hVexp := fun t ↦ basis_repr_change bV bV' (vV t) b'
    dsimp only [Cmat]
    simp_rw [hUexp, hVexp, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hCmat_ne : ∀ (bU : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV : Module.Basis (Fin r) (LaurentSeries K) V),
      ∃ a b : Fin r, Cmat bU bV a b ≠ 0 := by
    intro bU bV; by_contra h0; push Not at h0
    have h00 : Cmat bU0 bV0 ⟨0, hr1⟩ ⟨0, hr1⟩ = 0 := by
      rw [hCmat_change bU bU0 bV bV0]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by rw [h0 a b]; ring
    have h10 : Cmat bU0 bV0 ⟨0, hr1⟩ ⟨0, hr1⟩ = 1 := by
      dsimp only [Cmat]
      have hreU : ∀ t : Fin r,
          bU0.repr (uU t) ⟨0, hr1⟩ = if t = ⟨0, hr1⟩ then 1 else 0 := fun t ↦ by
        rw [← hbU0_eq t, bU0.repr_self, Finsupp.single_apply]
      have hreV : ∀ t : Fin r,
          bV0.repr (vV t) ⟨0, hr1⟩ = if t = ⟨0, hr1⟩ then 1 else 0 := fun t ↦ by
        rw [← hbV0_eq t, bV0.repr_self, Finsupp.single_apply]
      simp [hreU, hreV]
    rw [h10] at h00; exact one_ne_zero h00
  have hCmat_sum0 : ∀ (bU : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV : Module.Basis (Fin r) (LaurentSeries K) V),
      ∑ a : Fin r, ∑ b : Fin r, Cmat bU bV a b • ((bU a : F) * (bV b : F)) = 0 := by
    intro bU bV
    have h1 : ∀ t : Fin r, (u t : F) = ∑ a : Fin r, bU.repr (uU t) a • (bU a : F) := fun t ↦ by
      have h := congrArg Subtype.val (bU.sum_repr (uU t))
      rw [Submodule.coe_sum] at h; exact h.symm
    have h2 : ∀ t : Fin r, (v t : F) = ∑ b : Fin r, bV.repr (vV t) b • (bV b : F) := fun t ↦ by
      have h := congrArg Subtype.val (bV.sum_repr (vV t))
      rw [Submodule.coe_sum] at h; exact h.symm
    have hstep : ∑ a : Fin r, ∑ b : Fin r, Cmat bU bV a b • ((bU a : F) * (bV b : F)) =
        ∑ t : Fin r, (∑ a : Fin r, bU.repr (uU t) a • (bU a : F)) *
          (∑ b : Fin r, bV.repr (vV t) b • (bV b : F)) := by
      have hL : ∑ a : Fin r, ∑ b : Fin r, Cmat bU bV a b • ((bU a : F) * (bV b : F)) =
          ∑ p : (Fin r × Fin r) × Fin r,
            (bU.repr (uU p.2) p.1.1 * bV.repr (vV p.2) p.1.2) •
              ((bU p.1.1 : F) * (bV p.1.2 : F)) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          dsimp only [Cmat]; rw [Finset.sum_smul]
      have hR : ∑ t : Fin r, (∑ a : Fin r, bU.repr (uU t) a • (bU a : F)) *
            (∑ b : Fin r, bV.repr (vV t) b • (bV b : F)) =
          ∑ q : Fin r × (Fin r × Fin r),
            (bU.repr (uU q.1) q.2.1 * bV.repr (vV q.1) q.2.2) •
              ((bU q.2.1 : F) * (bV q.2.2 : F)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by simp only [Algebra.smul_def, map_mul]; ring
      rw [hL, hR]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ ↦ rfl
    rw [hstep]; simp_rw [← h1, ← h2]; exact hsum0
  let nuMat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → ℤ := fun bU bV ↦
    let supp : Finset (Fin r × Fin r) := Finset.univ.filter fun x ↦ Cmat bU bV x.1 x.2 ≠ 0
    have hne : supp.Nonempty := by
      obtain ⟨a, b, hab⟩ := hCmat_ne bU bV
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    supp.inf' hne fun x ↦ (Cmat bU bV x.1 x.2).order
  let gammaMat : Module.Basis (Fin r) (LaurentSeries K) U →
      Module.Basis (Fin r) (LaurentSeries K) V → Fin r → Fin r → K := fun bU bV a b ↦
    (Cmat bU bV a b).coeff (nuMat bU bV)
  have hnu_le : ∀ bU bV a b, Cmat bU bV a b ≠ 0 → nuMat bU bV ≤ (Cmat bU bV a b).order := by
    intro bU bV a b hab; dsimp only [nuMat]
    exact Finset.inf'_le (fun x : Fin r × Fin r ↦ (Cmat bU bV x.1 x.2).order)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)
  have hgamma_ne : ∀ bU bV, ∃ a b : Fin r, gammaMat bU bV a b ≠ 0 := by
    intro bU bV
    let supp : Finset (Fin r × Fin r) := Finset.univ.filter fun x ↦ Cmat bU bV x.1 x.2 ≠ 0
    have hne : supp.Nonempty := by
      obtain ⟨a, b, hab⟩ := hCmat_ne bU bV
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    obtain ⟨⟨a, b⟩, hmem, heq⟩ :=
      Finset.exists_mem_eq_inf' hne (fun x : Fin r × Fin r ↦ (Cmat bU bV x.1 x.2).order)
    refine ⟨a, b, ?_⟩
    change (Cmat bU bV a b).coeff (nuMat bU bV) ≠ 0
    have hord : nuMat bU bV = (Cmat bU bV a b).order := heq
    rw [hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr (Finset.mem_filter.mp hmem).2
  have hgamma_sum0 : ∀ (i : Fin g) (bU : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV : Module.Basis (Fin r) (LaurentSeries K) V),
      (∀ a, S.ordT i (bU a : F) = 0) → (∀ b, S.ordT i (bV b : F) = 0) →
      ∑ a : Fin r, ∑ b : Fin r,
        gammaMat bU bV a b • (S.lead i (bU a : F) * S.lead i (bV b : F)) = 0 := by
    intro i bU bV hordU hordV
    have hzero : (S.eval i (∑ a : Fin r, ∑ b : Fin r,
        Cmat bU bV a b • ((bU a : F) * (bV b : F)))).coeff (nuMat bU bV) = 0 := by
      rw [hCmat_sum0 bU bV, map_zero, HahnSeries.coeff_zero]
    rw [map_sum, HahnSeries.coeff_sum] at hzero
    rw [← hzero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hba_ne : (bU a : F) ≠ 0 := fun h0 ↦ bU.ne_zero a (Subtype.ext h0)
    have hbb_ne : (bV b : F) ≠ 0 := fun h0 ↦ bV.ne_zero b (Subtype.ext h0)
    have hprod_ne : (bU a : F) * (bV b : F) ≠ 0 := mul_ne_zero hba_ne hbb_ne
    have hprod_ord0 : S.ordT i ((bU a : F) * (bV b : F)) = 0 := by
      rw [S.ordT_mul i hba_ne hbb_ne, hordU a, hordV b, add_zero]
    by_cases hCab : Cmat bU bV a b = 0
    · simp [gammaMat, hCab]
    · have hle := hnu_le bU bV a b hCab
      have hterm_ord : S.ordT i (Cmat bU bV a b • ((bU a : F) * (bV b : F))) =
          (Cmat bU bV a b).order := by
        rw [S.ordT_smul i hCab hprod_ne, hprod_ord0, add_zero]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0a : gammaMat bU bV a b = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
        have hlt' : nuMat bU bV <
            (S.eval i (Cmat bU bV a b • ((bU a : F) * (bV b : F)))).order := by
          rw [← S.ordT_def, hterm_ord]; exact hlt
        rw [h0a, zero_smul, HahnSeries.coeff_eq_zero_of_lt_order hlt']
      · rw [heq, ← hterm_ord, S.ordT_def, ← HahnSeries.leadingCoeff_eq, ← S.lead_def,
          S.lead_smul i hCab, S.lead_mul i]
        dsimp only [gammaMat]; rw [heq, HahnSeries.leadingCoeff_eq, Algebra.smul_def]
  have hgamma_change : ∀ (i : Fin g)
      (bU bU' : Module.Basis (Fin r) (LaurentSeries K) U)
      (bV bV' : Module.Basis (Fin r) (LaurentSeries K) V),
      (∀ a, S.ordT i (bU a : F) = 0) → LinearIndependent K (fun a ↦ S.lead i (bU a : F)) →
      (∀ a, S.ordT i (bU' a : F) = 0) → LinearIndependent K (fun a ↦ S.lead i (bU' a : F)) →
      (∀ b, S.ordT i (bV b : F) = 0) → LinearIndependent K (fun b ↦ S.lead i (bV b : F)) →
      (∀ b, S.ordT i (bV' b : F) = 0) → LinearIndependent K (fun b ↦ S.lead i (bV' b : F)) →
      ∀ a' b', gammaMat bU' bV' a' b' =
        ∑ a : Fin r, ∑ b : Fin r,
          gammaMat bU bV a b * (bU'.repr (bU a) a').coeff 0 * (bV'.repr (bV b) b').coeff 0 := by
    intro i bU bU' bV bV' hordU hliU hordU' hliU' hordV hliV hordV' hliV'
    have hnnA : ∀ a a', bU'.repr (bU a) a' ≠ 0 → 0 ≤ (bU'.repr (bU a) a').order :=
      fun a a' hne ↦ by
        have h := S.ordT_eq_inf_of_adapted hordU' hliU'
          (fun h0 ↦ bU.ne_zero a (Subtype.ext h0)) a' hne
        rwa [hordU a] at h
    have hnnB : ∀ b b', bV'.repr (bV b) b' ≠ 0 → 0 ≤ (bV'.repr (bV b) b').order :=
      fun b b' hne ↦ by
        have h := S.ordT_eq_inf_of_adapted hordV' hliV'
          (fun h0 ↦ bV.ne_zero b (Subtype.ext h0)) b' hne
        rwa [hordV b] at h
    have hnnA' : ∀ a' a, bU.repr (bU' a') a ≠ 0 → 0 ≤ (bU.repr (bU' a') a).order :=
      fun a' a hne ↦ by
        have h := S.ordT_eq_inf_of_adapted hordU hliU
          (fun h0 ↦ bU'.ne_zero a' (Subtype.ext h0)) a hne
        rwa [hordU' a'] at h
    have hnnB' : ∀ b' b, bV.repr (bV' b') b ≠ 0 → 0 ≤ (bV.repr (bV' b') b).order :=
      fun b' b hne ↦ by
        have h := S.ordT_eq_inf_of_adapted hordV hliV
          (fun h0 ↦ bV'.ne_zero b' (Subtype.ext h0)) b hne
        rwa [hordV' b'] at h
    have hnu_ge : nuMat bU bV ≤ nuMat bU' bV' := by
      obtain ⟨a', b', hne'⟩ := hgamma_ne bU' bV'
      by_contra hlt; push Not at hlt
      have h0 : (Cmat bU' bV' a' b').coeff (nuMat bU' bV') = 0 := by
        rw [hCmat_change bU bU' bV bV' a' b', HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun b _ ↦
          (laurent_mul3_coeff _ _ _ (nuMat bU bV) (hnu_le bU bV a b) (hnnA a a') (hnnB b b')).1
            _ hlt
      exact hne' h0
    have hnu_le' : nuMat bU' bV' ≤ nuMat bU bV := by
      obtain ⟨a, b, hne⟩ := hgamma_ne bU bV
      by_contra hlt; push Not at hlt
      have h0 : (Cmat bU bV a b).coeff (nuMat bU bV) = 0 := by
        rw [hCmat_change bU' bU bV' bV a b, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun a' _ ↦ ?_
        rw [HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun b' _ ↦
          (laurent_mul3_coeff _ _ _ (nuMat bU' bV') (hnu_le bU' bV' a' b')
            (hnnA' a' a) (hnnB' b' b)).1 _ hlt
      exact hne h0
    have hnu_eq : nuMat bU' bV' = nuMat bU bV := le_antisymm hnu_le' hnu_ge
    intro a' b'
    dsimp only [gammaMat]; rw [hnu_eq, hCmat_change bU bU' bV bV' a' b', HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun b _ ↦
      (laurent_mul3_coeff _ _ _ (nuMat bU bV) (hnu_le bU bV a b) (hnnA a a') (hnnB b b')).2
  have hcomp_ex : ∀ i : Fin g, _ := fun i ↦
    S.exists_component_petri_data hpq hU_le hV_le hfinU hfinV gammaMat hgamma_ne i
      (hgamma_sum0 i) (hgamma_change i)
  choose wUc wVc Γc hΓc hspec using hcomp_ex
  let mp : Fin g → ℤ := fun i ↦
    tensorMinOrd p (wUc i) (wVc i) (Γc i) (hΓc i) +
      S.aspectDivisor D i p + S.aspectDivisor (K' - D) i p
  let mq : Fin g → ℤ := fun i ↦
    tensorMinOrd q (wUc i) (wVc i) (Γc i) (hΓc i) +
      S.aspectDivisor D i q + S.aspectDivisor (K' - D) i q
  have hmp_nn : ∀ i : Fin g, 0 ≤ mp i := fun i ↦ by
    obtain ⟨a, b, _, heq⟩ := exists_eq_tensorMinOrd p (wUc i) (wVc i) (Γc i) (hΓc i)
    have h1 := (S.vanishP_add_vanishQ_le hpq D i ((hspec i).1.ne_zero a) ((hspec i).2.2.1 a)).1
    have h2 :=
      (S.vanishP_add_vanishQ_le hpq (K' - D) i ((hspec i).2.1.ne_zero b) ((hspec i).2.2.2.1 b)).1
    rw [S.vanishP_def] at h1 h2; dsimp only [mp]; linarith
  have hmq_nn : ∀ i : Fin g, 0 ≤ mq i := fun i ↦ by
    obtain ⟨a, b, _, heq⟩ := exists_eq_tensorMinOrd q (wUc i) (wVc i) (Γc i) (hΓc i)
    have h1 := (S.vanishP_add_vanishQ_le hpq D i ((hspec i).1.ne_zero a) ((hspec i).2.2.1 a)).2.1
    have h2 :=
      (S.vanishP_add_vanishQ_le hpq (K' - D) i ((hspec i).2.1.ne_zero b) ((hspec i).2.2.2.1 b)).2.1
    rw [S.vanishQ_def] at h1 h2; dsimp only [mq]; linarith
  have hcomp_step : ∀ i : Fin g, 2 * (i : ℤ) ≤ mp i → mq i ≤ 2 * (g : ℤ) - 4 - 2 * (i : ℤ) :=
    fun i hmp_ge ↦ S.petri_component_step hpq hnontors hdegK i (hK_asp i)
      (hspec i).1 (hspec i).2.1 (hspec i).2.2.1 (hspec i).2.2.2.1
      (hspec i).2.2.2.2.1 (hspec i).2.2.2.2.2.2.1
      (hΓc i) (hspec i).2.2.2.2.2.2.2.2.1 hmp_ge
  have hcross_step : ∀ (k : ℕ) (hk : k + 1 < g),
      2 * (g : ℤ) - 2 ≤ mq ⟨k, Nat.lt_of_succ_lt hk⟩ + mp ⟨k + 1, hk⟩ := fun k hk ↦
    S.petri_crossing_step hpq hdegK hU_le hV_le hfinU hfinV uU vV Cmat (fun _ _ _ _ ↦ rfl)
      nuMat hnu_le gammaMat (fun _ _ _ _ ↦ rfl) hgamma_ne k hk
      (fun bU bV hoU hlU hoV hlV hqU hqV ↦ by
        dsimp only [mq]
        rw [((hspec ⟨k, Nat.lt_of_succ_lt hk⟩).2.2.2.2.2.2.2.2.2 bU bV hoU hlU hoV hlV).2 hqU hqV])
      (fun bU' bV' hoU hlU hoV hlV hpU hpV ↦ by
        dsimp only [mp]
        rw [((hspec ⟨k + 1, hk⟩).2.2.2.2.2.2.2.2.2 bU' bV' hoU hlU hoV hlV).1 hpU hpV])
  have hind : ∀ (k : ℕ) (hk : k < g), 2 * (k : ℤ) ≤ mp ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa using hmp_nn ⟨0, hk⟩
    | succ k ihk =>
      intro hk
      have hk0 : k < g := Nat.lt_of_succ_lt hk
      have h1 := hcomp_step ⟨k, hk0⟩ (ihk hk0)
      have h2 := hcross_step k hk
      dsimp only at h1; push_cast; linarith
  let klast : Fin g := ⟨g - 1, Nat.sub_lt hg Nat.one_pos⟩
  have hlast_mp : 2 * ((g - 1 : ℕ) : ℤ) ≤ mp klast := hind (g - 1) (Nat.sub_lt hg Nat.one_pos)
  have hlast_mq := hcomp_step klast hlast_mp
  have hlast_nn := hmq_nn klast
  have hcast : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
  dsimp only [klast] at hlast_mq hlast_nn
  rw [hcast] at hlast_mq
  omega

end MainPetri

end EllipticChainSpec

end AlgebraicGeometry
