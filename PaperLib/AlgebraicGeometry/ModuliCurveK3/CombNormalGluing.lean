module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.NullstellensatzCover
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombAffineCover.SmoothCover

/-!
# Normal Sheaf Restriction, Transport, and Affine Gluing

General commutative-algebraic sheaf gluing for normal-module sections `I →ₗ[A] (A ⧸ I)`:

1. `restrictNormalAway`: canonical restriction of `ν : I →ₗ[A] (A ⧸ I)` to
   `Localization.Away s`;
2. `transportNormal`: transport along any ring isomorphism `e : R₁ ≃+* R₂` carrying `I₁` to
   `I₂`;
3. `restrictNormalOfDvd`: functorial restriction from `Localization.Away s` to
   `Localization.Away t` when `s ∣ t`;
4. `exists_unique_glue_normal`: unique affine gluing over any finite cover `s : ι → A` with
   `I ⊔ Ideal.span (Set.range s) = ⊤`.

## Main declarations

* `AlgebraicGeometry.quotMapAway`, `AlgebraicGeometry.quotMapAway_mk`.
* `AlgebraicGeometry.exists_restrictNormalAway`, `AlgebraicGeometry.restrictNormalAway`,
  `AlgebraicGeometry.restrictNormalAway_apply`, `AlgebraicGeometry.normalAway_ext`,
  `AlgebraicGeometry.restrictNormalAway_add`, `AlgebraicGeometry.restrictNormalAway_sub`,
  `AlgebraicGeometry.restrictNormalAway_zero`.
* `AlgebraicGeometry.transportNormal`, `AlgebraicGeometry.transportNormal_apply`,
  `AlgebraicGeometry.transportNormal_add`, `AlgebraicGeometry.transportNormal_sub`,
  `AlgebraicGeometry.transportNormal_zero`.
* `AlgebraicGeometry.le_comap_locAwayLiftOfDvd`, `AlgebraicGeometry.exists_restrictNormalOfDvd`,
  `AlgebraicGeometry.restrictNormalOfDvd`, `AlgebraicGeometry.restrictNormalOfDvd_algebraMap`,
  `AlgebraicGeometry.restrictNormalOfDvd_apply`,
  `AlgebraicGeometry.restrictNormalOfDvd_restrictNormalAway`.
* `AlgebraicGeometry.exists_unique_glue_normal`,
  `AlgebraicGeometry.exists_unique_glue_normal_nontrivial_witness`.
-/

@[expose] public section

open scoped BigOperators

namespace AlgebraicGeometry

section NormalSheafGluing

/-- Quotient ring homomorphism `A ⧸ I →+* Localization.Away s ⧸ I_s` induced by
`algebraMap A (Localization.Away s)`. -/
noncomputable def quotMapAway {A : Type*} [CommRing A] (I : Ideal A) (s : A) :
    (A ⧸ I) →+* (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I) :=
  Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away s)) I)
    (algebraMap A (Localization.Away s)) Ideal.le_comap_map

/-- Action of `quotMapAway I s` on a coset `Ideal.Quotient.mk I a`. -/
@[simp]
theorem quotMapAway_mk {A : Type*} [CommRing A] (I : Ideal A) (s : A) (a : A) :
    quotMapAway I s (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.Away s)) I)
        (algebraMap A (Localization.Away s) a) :=
  rfl

private theorem quotMapAway_smul {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    (c : A) (y : A ⧸ I) :
    quotMapAway I s (c • y) = algebraMap A (Localization.Away s) c • quotMapAway I s y := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.algebraMap_eq, ← map_mul, quotMapAway_mk, quotMapAway_mk, map_mul, map_mul]

/-- Existence of the canonical restriction of `ν : I →ₗ[A] (A ⧸ I)` to
`Localization.Away s`. -/
theorem exists_restrictNormalAway {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    (ν : I →ₗ[A] (A ⧸ I)) :
    ∃ φ : Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
        (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I),
      ∀ a : I, φ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩ =
        quotMapAway I s (ν a) := by
  classical
  let As := Localization.Away s
  let Is := Ideal.map (algebraMap A As) I
  let qm : (A ⧸ I) →+* (As ⧸ Is) := quotMapAway I s
  let invS : As := IsLocalization.Away.invSelf s
  have hcancel : ∀ n : ℕ, invS ^ n * algebraMap A As (s ^ n) = 1 := fun n ↦ by
    rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  have hrep : ∀ x : Is, ∃ (m : ℕ) (a : I),
      x.1 * algebraMap A As s ^ m = algebraMap A As a.1 := fun x ↦ by
    obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) As).mp x.2
    refine ⟨m, ⟨a, ha⟩, ?_⟩
    simpa [map_pow] using hmul
  have hwd : ∀ {x : Is} {m₁ m₂ : ℕ} {a₁ a₂ : I},
      x.1 * algebraMap A As s ^ m₁ = algebraMap A As a₁.1 →
      x.1 * algebraMap A As s ^ m₂ = algebraMap A As a₂.1 →
      invS ^ m₁ • qm (ν a₁) = invS ^ m₂ • qm (ν a₂) := by
    intro x m₁ m₂ a₁ a₂ h1 h2
    have heq : algebraMap A As (s ^ m₂ * a₁.1) = algebraMap A As (s ^ m₁ * a₂.1) := by
      rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]; ring
    rw [IsLocalization.eq_iff_exists (Submonoid.powers s)] at heq
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := heq
    have hsub : ((s ^ (k + m₂)) • a₁ : I) = (s ^ (k + m₁)) • a₂ := Subtype.ext (by
      change s ^ (k + m₂) * a₁.1 = s ^ (k + m₁) * a₂.1
      dsimp only at hk
      calc s ^ (k + m₂) * a₁.1 = s ^ k * (s ^ m₂ * a₁.1) := by rw [pow_add, mul_assoc]
        _ = s ^ k * (s ^ m₁ * a₂.1) := hk
        _ = s ^ (k + m₁) * a₂.1 := by rw [pow_add, mul_assoc])
    have hν := congrArg (fun z : I ↦ qm (ν z)) hsub
    rw [LinearMap.map_smul, LinearMap.map_smul, quotMapAway_smul, quotMapAway_smul] at hν
    have hsmul := congrArg (fun z : As ⧸ Is ↦ invS ^ (k + m₁ + m₂) • z) hν
    rw [smul_smul, smul_smul] at hsmul
    have hL : invS ^ (k + m₁ + m₂) * algebraMap A As (s ^ (k + m₂)) = invS ^ m₁ := by
      rw [show k + m₁ + m₂ = m₁ + (k + m₂) by omega, pow_add, mul_assoc, hcancel, mul_one]
    have hR : invS ^ (k + m₁ + m₂) * algebraMap A As (s ^ (k + m₁)) = invS ^ m₂ := by
      rw [show k + m₁ + m₂ = m₂ + (k + m₁) by omega, pow_add, mul_assoc, hcancel, mul_one]
    rw [hL, hR] at hsmul
    exact hsmul
  choose m a hma using hrep
  refine ⟨
    { toFun := fun x ↦ invS ^ m x • qm (ν (a x))
      map_add' := fun x y ↦ ?_
      map_smul' := fun r x ↦ ?_ }, fun b ↦ ?_⟩
  · have hsum : (x + y).1 * algebraMap A As s ^ (m x + m y) =
        algebraMap A As ((s ^ m y • a x + s ^ m x • a y : I).1) := by
      change (x.1 + y.1) * algebraMap A As s ^ (m x + m y) =
        algebraMap A As (s ^ m y * (a x).1 + s ^ m x * (a y).1)
      rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add, add_mul, ← hma x, ← hma y]
      ring
    rw [hwd (hma (x + y)) hsum, map_add, LinearMap.map_smul, LinearMap.map_smul, map_add, smul_add,
      quotMapAway_smul, quotMapAway_smul, smul_smul, smul_smul]
    have h1 : invS ^ (m x + m y) * algebraMap A As (s ^ m y) = invS ^ m x := by
      rw [pow_add, mul_assoc, hcancel, mul_one]
    have h2 : invS ^ (m x + m y) * algebraMap A As (s ^ m x) = invS ^ m y := by
      rw [add_comm, pow_add, mul_assoc, hcancel, mul_one]
    rw [h1, h2]
  · simp only [RingHom.id_apply]
    obtain ⟨k, c, hrc⟩ := IsLocalization.Away.surj s r
    have hmul : (r • x).1 * algebraMap A As s ^ (k + m x) =
        algebraMap A As ((c • a x : I).1) := by
      change (r * x.1) * algebraMap A As s ^ (k + m x) = algebraMap A As (c * (a x).1)
      rw [pow_add, map_mul, ← hrc, ← hma x]; ring
    rw [hwd (hma (r • x)) hmul, LinearMap.map_smul, quotMapAway_smul, smul_smul, smul_smul]
    have hr_eq : r = invS ^ k * algebraMap A As c := by
      have h1 : invS ^ k * algebraMap A As s ^ k = 1 := by
        rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
      calc r = r * (invS ^ k * algebraMap A As s ^ k) := by rw [h1, mul_one]
        _ = invS ^ k * (r * algebraMap A As s ^ k) := by ring
        _ = invS ^ k * algebraMap A As c := by rw [hrc]
    rw [hr_eq, pow_add]; congr 1; ring
  · have h0 : (⟨algebraMap A As b.1, Ideal.mem_map_of_mem _ b.2⟩ : Is).1 *
        algebraMap A As s ^ 0 = algebraMap A As b.1 := by simp
    change invS ^ m ⟨algebraMap A As b.1, Ideal.mem_map_of_mem _ b.2⟩ •
        qm (ν (a ⟨algebraMap A As b.1, Ideal.mem_map_of_mem _ b.2⟩)) = qm (ν b)
    simpa only [pow_zero, one_smul] using
      hwd (hma ⟨algebraMap A As b.1, Ideal.mem_map_of_mem _ b.2⟩) h0

/-- Restriction of a normal-module section `ν : I →ₗ[A] (A ⧸ I)` to the principal open
`Localization.Away s`. -/
noncomputable def restrictNormalAway {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    (ν : I →ₗ[A] (A ⧸ I)) :
    Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I) :=
  (exists_restrictNormalAway I s ν).choose

/-- Value of `restrictNormalAway I s ν` on the image of an element `a : I`. -/
@[simp]
theorem restrictNormalAway_apply {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    (ν : I →ₗ[A] (A ⧸ I)) (a : I) :
    restrictNormalAway I s ν
        ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩ =
      quotMapAway I s (ν a) :=
  (exists_restrictNormalAway I s ν).choose_spec a

/-- Two `Localization.Away s`-linear normal sections agree iff they agree on `algebraMap A _ a`
for every `a ∈ I`. -/
theorem normalAway_ext {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    {φ₁ φ₂ : Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I)}
    (h : ∀ a : I,
      φ₁ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩ =
        φ₂ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩) :
    φ₁ = φ₂ := by
  ext x
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) (Localization.Away s)).mp x.2
  have hx : x = (IsLocalization.Away.invSelf s : Localization.Away s) ^ m •
      (⟨algebraMap A (Localization.Away s) a, Ideal.mem_map_of_mem _ ha⟩ :
        Ideal.map (algebraMap A (Localization.Away s)) I) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    have h1 : (IsLocalization.Away.invSelf s : Localization.Away s) ^ m *
        algebraMap A (Localization.Away s) s ^ m = 1 := by
      rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
    have hmul' : x.1 * algebraMap A (Localization.Away s) s ^ m =
        algebraMap A (Localization.Away s) a := by simpa [map_pow] using hmul
    calc x.1 = x.1 * ((IsLocalization.Away.invSelf s : Localization.Away s) ^ m *
            algebraMap A (Localization.Away s) s ^ m) := by rw [h1, mul_one]
      _ = (IsLocalization.Away.invSelf s : Localization.Away s) ^ m *
            (x.1 * algebraMap A (Localization.Away s) s ^ m) := by ring
      _ = (IsLocalization.Away.invSelf s : Localization.Away s) ^ m *
            algebraMap A (Localization.Away s) a := by rw [hmul']
  rw [hx, LinearMap.map_smul, LinearMap.map_smul, h ⟨a, ha⟩]

/-- Additivity of `restrictNormalAway I s` in the normal-module section. -/
theorem restrictNormalAway_add {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    (ν₁ ν₂ : I →ₗ[A] (A ⧸ I)) :
    restrictNormalAway I s (ν₁ + ν₂) =
      restrictNormalAway I s ν₁ + restrictNormalAway I s ν₂ :=
  normalAway_ext I s fun a ↦ by simp

/-- Compatibility of `restrictNormalAway I s` with subtraction of normal-module sections. -/
theorem restrictNormalAway_sub {A : Type*} [CommRing A] (I : Ideal A) (s : A)
    (ν₁ ν₂ : I →ₗ[A] (A ⧸ I)) :
    restrictNormalAway I s (ν₁ - ν₂) =
      restrictNormalAway I s ν₁ - restrictNormalAway I s ν₂ :=
  normalAway_ext I s fun a ↦ by simp

/-- The zero normal-module section restricts to the zero section on `Localization.Away s`. -/
@[simp]
theorem restrictNormalAway_zero {A : Type*} [CommRing A] (I : Ideal A) (s : A) :
    restrictNormalAway I s 0 = 0 :=
  normalAway_ext I s fun a ↦ by simp

/-- Transport a normal-module section along a ring isomorphism `e : R₁ ≃+* R₂` carrying `I₁`
to `I₂`. -/
noncomputable def transportNormal {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (he : Ideal.map e.toRingHom I₁ = I₂)
    (φ : I₁ →ₗ[R₁] (R₁ ⧸ I₁)) : I₂ →ₗ[R₂] (R₂ ⧸ I₂) :=
  let qm : (R₁ ⧸ I₁) →+* (R₂ ⧸ I₂) :=
    Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map)
  have hmem : ∀ y : I₂, e.symm y.1 ∈ I₁ := fun y ↦ by
    have hy : y.1 ∈ Ideal.map e.toRingHom I₁ := he ▸ y.2
    obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy
    have : e.symm y.1 = x := by rw [← hxy]; exact e.symm_apply_apply x
    rw [this]; exact hx
  { toFun := fun y ↦ qm (φ ⟨e.symm y.1, hmem y⟩)
    map_add' := fun y₁ y₂ ↦ by
      have harg : (⟨e.symm (y₁ + y₂).1, hmem (y₁ + y₂)⟩ : I₁) =
          ⟨e.symm y₁.1, hmem y₁⟩ + ⟨e.symm y₂.1, hmem y₂⟩ :=
        Subtype.ext (map_add e.symm _ _)
      rw [harg, map_add, map_add]
    map_smul' := fun r y ↦ by
      simp only [RingHom.id_apply]
      have harg : (⟨e.symm (r • y).1, hmem (r • y)⟩ : I₁) =
          e.symm r • ⟨e.symm y.1, hmem y⟩ := Subtype.ext (map_mul e.symm _ _)
      rw [harg, LinearMap.map_smul]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ ⟨e.symm y.1, hmem y⟩)
      rw [← hb]
      rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.algebraMap_eq, ← map_mul]
      change Ideal.Quotient.mk I₂ (e (e.symm r * b)) =
        Ideal.Quotient.mk I₂ r * Ideal.Quotient.mk I₂ (e b)
      rw [map_mul, e.apply_symm_apply, map_mul] }

/-- Value of `transportNormal e he φ` on the image of an element `x : I₁` under `e`. -/
@[simp]
theorem transportNormal_apply {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (he : Ideal.map e.toRingHom I₁ = I₂)
    (φ : I₁ →ₗ[R₁] (R₁ ⧸ I₁)) (x : I₁) :
    transportNormal e he φ ⟨e x.1, he ▸ Ideal.mem_map_of_mem e.toRingHom x.2⟩ =
      Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map) (φ x) := by
  change Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map)
      (φ ⟨e.symm (e x.1), _⟩) = _
  congr 1
  exact congrArg φ (Subtype.ext (e.symm_apply_apply x.1))

/-- Additivity of `transportNormal e he` in the normal-module section. -/
theorem transportNormal_add {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (he : Ideal.map e.toRingHom I₁ = I₂)
    (φ₁ φ₂ : I₁ →ₗ[R₁] (R₁ ⧸ I₁)) :
    transportNormal e he (φ₁ + φ₂) =
      transportNormal e he φ₁ + transportNormal e he φ₂ := by
  ext y
  change Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map)
        ((φ₁ + φ₂) _) =
      Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map) (φ₁ _) +
        Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map) (φ₂ _)
  rw [LinearMap.add_apply, map_add]

/-- Compatibility of `transportNormal e he` with subtraction of normal-module sections. -/
theorem transportNormal_sub {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (he : Ideal.map e.toRingHom I₁ = I₂)
    (φ₁ φ₂ : I₁ →ₗ[R₁] (R₁ ⧸ I₁)) :
    transportNormal e he (φ₁ - φ₂) =
      transportNormal e he φ₁ - transportNormal e he φ₂ := by
  ext y
  change Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map)
        ((φ₁ - φ₂) _) =
      Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map) (φ₁ _) -
        Ideal.quotientMap I₂ e.toRingHom (by rw [← he]; exact Ideal.le_comap_map) (φ₂ _)
  rw [LinearMap.sub_apply, map_sub]

/-- Transporting the zero normal-module section along `e` yields the zero section. -/
@[simp]
theorem transportNormal_zero {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {I₁ : Ideal R₁} {I₂ : Ideal R₂}
    (he : Ideal.map e.toRingHom I₁ = I₂) :
    transportNormal e he 0 = 0 := by
  ext y
  have hy_map : y.1 ∈ Ideal.map e.toRingHom I₁ := by rw [he]; exact y.2
  obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hy_map
  have hx' : e x ∈ I₂ := by rw [← he]; exact Ideal.mem_map_of_mem e.toRingHom hx
  have hy : y = ⟨e x, hx'⟩ := Subtype.ext hxy.symm
  rw [hy]
  change transportNormal e he 0 ⟨e x, _⟩ = 0
  rw [transportNormal_apply e he 0 ⟨x, hx⟩, LinearMap.zero_apply, map_zero]

/-- Pullback containment of localized ideals along `locAwayLiftOfDvd`. -/
theorem le_comap_locAwayLiftOfDvd {A : Type*} [CommRing A] (I : Ideal A) {s t : A}
    (hdvd : s ∣ t) :
    Ideal.map (algebraMap A (Localization.Away s)) I ≤
      Ideal.comap (locAwayLiftOfDvd hdvd) (Ideal.map (algebraMap A (Localization.Away t)) I) :=
  Ideal.map_le_iff_le_comap.mp (by rw [map_ideal_locAwayLiftOfDvd hdvd I])

/-- Existence of functorial restriction of a normal section along `s ∣ t`. -/
theorem exists_restrictNormalOfDvd {A : Type*} [CommRing A] (I : Ideal A) {s t : A}
    (hdvd : s ∣ t)
    (φ : Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I)) :
    ∃ ψ : Ideal.map (algebraMap A (Localization.Away t)) I →ₗ[Localization.Away t]
        (Localization.Away t ⧸ Ideal.map (algebraMap A (Localization.Away t)) I),
      ∀ a : I, ψ ⟨algebraMap A (Localization.Away t) a.1, Ideal.mem_map_of_mem _ a.2⟩ =
        Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t)) I)
          (locAwayLiftOfDvd hdvd) (le_comap_locAwayLiftOfDvd I hdvd)
          (φ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩) := by
  classical
  let As := Localization.Away s
  let At := Localization.Away t
  let Is := Ideal.map (algebraMap A As) I
  let It := Ideal.map (algebraMap A At) I
  let f : As →+* At := locAwayLiftOfDvd hdvd
  let qm : (As ⧸ Is) →+* (At ⧸ It) :=
    Ideal.quotientMap It f (le_comap_locAwayLiftOfDvd I hdvd)
  let invT : At := IsLocalization.Away.invSelf t
  have hcancel : ∀ n : ℕ, invT ^ n * algebraMap A At (t ^ n) = 1 := fun n ↦ by
    rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
  have hqm_smul : ∀ (c : A) (y : As ⧸ Is),
      qm (algebraMap A As c • y) = algebraMap A At c • qm y := by
    intro c y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq, ← map_mul]
    change Ideal.Quotient.mk It (f (algebraMap A As c * b)) =
      Ideal.Quotient.mk It (algebraMap A At c) * Ideal.Quotient.mk It (f b)
    rw [map_mul, locAwayLiftOfDvd_algebraMap, map_mul]
  have hrep : ∀ x : It, ∃ (m : ℕ) (a : I),
      x.1 * algebraMap A At t ^ m = algebraMap A At a.1 := fun x ↦ by
    obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers t) At).mp x.2
    exact ⟨m, ⟨a, ha⟩, by simpa [map_pow] using hmul⟩
  have hwd : ∀ {x : It} {m₁ m₂ : ℕ} {a₁ a₂ : I},
      x.1 * algebraMap A At t ^ m₁ = algebraMap A At a₁.1 →
      x.1 * algebraMap A At t ^ m₂ = algebraMap A At a₂.1 →
      invT ^ m₁ • qm (φ ⟨algebraMap A As a₁.1, Ideal.mem_map_of_mem _ a₁.2⟩) =
        invT ^ m₂ • qm (φ ⟨algebraMap A As a₂.1, Ideal.mem_map_of_mem _ a₂.2⟩) := by
    intro x m₁ m₂ a₁ a₂ h1 h2
    have heq : algebraMap A At (t ^ m₂ * a₁.1) = algebraMap A At (t ^ m₁ * a₂.1) := by
      rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]; ring
    rw [IsLocalization.eq_iff_exists (Submonoid.powers t)] at heq
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := heq
    have hsub : (algebraMap A As (t ^ (k + m₂)) •
          (⟨algebraMap A As a₁.1, Ideal.mem_map_of_mem _ a₁.2⟩ : Is)) =
        algebraMap A As (t ^ (k + m₁)) •
          (⟨algebraMap A As a₂.1, Ideal.mem_map_of_mem _ a₂.2⟩ : Is) := Subtype.ext (by
      rw [Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, smul_eq_mul,
        ← map_mul, ← map_mul]
      dsimp only at hk
      exact congrArg (algebraMap A As) (by
        calc t ^ (k + m₂) * a₁.1 = t ^ k * (t ^ m₂ * a₁.1) := by rw [pow_add, mul_assoc]
          _ = t ^ k * (t ^ m₁ * a₂.1) := hk
          _ = t ^ (k + m₁) * a₂.1 := by rw [pow_add, mul_assoc]))
    have hφ := congrArg (fun z : Is ↦ qm (φ z)) hsub
    rw [LinearMap.map_smul, LinearMap.map_smul, hqm_smul, hqm_smul] at hφ
    have hsmul := congrArg (fun z : At ⧸ It ↦ invT ^ (k + m₁ + m₂) • z) hφ
    rw [smul_smul, smul_smul] at hsmul
    have hL : invT ^ (k + m₁ + m₂) * algebraMap A At (t ^ (k + m₂)) = invT ^ m₁ := by
      rw [show k + m₁ + m₂ = m₁ + (k + m₂) by omega, pow_add, mul_assoc, hcancel, mul_one]
    have hR : invT ^ (k + m₁ + m₂) * algebraMap A At (t ^ (k + m₁)) = invT ^ m₂ := by
      rw [show k + m₁ + m₂ = m₂ + (k + m₁) by omega, pow_add, mul_assoc, hcancel, mul_one]
    rw [hL, hR] at hsmul
    exact hsmul
  choose m a hma using hrep
  refine ⟨
    { toFun := fun x ↦
        invT ^ m x • qm (φ ⟨algebraMap A As (a x).1, Ideal.mem_map_of_mem _ (a x).2⟩)
      map_add' := fun x y ↦ ?_
      map_smul' := fun r x ↦ ?_ }, fun b ↦ ?_⟩
  · have hsum : (x + y).1 * algebraMap A At t ^ (m x + m y) =
        algebraMap A At ((t ^ m y • a x + t ^ m x • a y : I).1) := by
      change (x.1 + y.1) * algebraMap A At t ^ (m x + m y) =
        algebraMap A At (t ^ m y * (a x).1 + t ^ m x * (a y).1)
      rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add, add_mul, ← hma x, ← hma y]; ring
    rw [hwd (hma (x + y)) hsum]
    have harg : (⟨algebraMap A As ((t ^ m y • a x + t ^ m x • a y : I).1),
          Ideal.mem_map_of_mem _ (t ^ m y • a x + t ^ m x • a y).2⟩ : Is) =
        algebraMap A As (t ^ m y) •
            ⟨algebraMap A As (a x).1, Ideal.mem_map_of_mem _ (a x).2⟩ +
          algebraMap A As (t ^ m x) •
            ⟨algebraMap A As (a y).1, Ideal.mem_map_of_mem _ (a y).2⟩ := by
      apply Subtype.ext
      dsimp only
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, map_add, map_mul]
    rw [harg, map_add, LinearMap.map_smul, LinearMap.map_smul, map_add, smul_add,
      hqm_smul, hqm_smul, smul_smul, smul_smul]
    have h1 : invT ^ (m x + m y) * algebraMap A At (t ^ m y) = invT ^ m x := by
      rw [pow_add, mul_assoc, hcancel, mul_one]
    have h2 : invT ^ (m x + m y) * algebraMap A At (t ^ m x) = invT ^ m y := by
      rw [add_comm, pow_add, mul_assoc, hcancel, mul_one]
    rw [h1, h2]
  · simp only [RingHom.id_apply]
    obtain ⟨k, c, hrc⟩ := IsLocalization.Away.surj t r
    have hmul : (r • x).1 * algebraMap A At t ^ (k + m x) =
        algebraMap A At ((c • a x : I).1) := by
      change (r * x.1) * algebraMap A At t ^ (k + m x) = algebraMap A At (c * (a x).1)
      rw [pow_add, map_mul, ← hrc, ← hma x]; ring
    rw [hwd (hma (r • x)) hmul]
    have harg : (⟨algebraMap A As ((c • a x : I).1),
          Ideal.mem_map_of_mem _ (c • a x).2⟩ : Is) =
        algebraMap A As c • ⟨algebraMap A As (a x).1, Ideal.mem_map_of_mem _ (a x).2⟩ := by
      apply Subtype.ext
      dsimp only
      simp only [Submodule.coe_smul, smul_eq_mul, map_mul]
    rw [harg, LinearMap.map_smul, hqm_smul, smul_smul, smul_smul]
    have hr_eq : r = invT ^ k * algebraMap A At c := by
      have h1 : invT ^ k * algebraMap A At t ^ k = 1 := by
        rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
      calc r = r * (invT ^ k * algebraMap A At t ^ k) := by rw [h1, mul_one]
        _ = invT ^ k * (r * algebraMap A At t ^ k) := by ring
        _ = invT ^ k * algebraMap A At c := by rw [hrc]
    rw [hr_eq, pow_add]; congr 1; ring
  · have h0 : (⟨algebraMap A At b.1, Ideal.mem_map_of_mem _ b.2⟩ : It).1 *
        algebraMap A At t ^ 0 = algebraMap A At b.1 := by simp
    change invT ^ m ⟨algebraMap A At b.1, Ideal.mem_map_of_mem _ b.2⟩ •
        qm (φ ⟨algebraMap A As
          (a ⟨algebraMap A At b.1, Ideal.mem_map_of_mem _ b.2⟩).1, _⟩) =
      qm (φ ⟨algebraMap A As b.1, Ideal.mem_map_of_mem _ b.2⟩)
    simpa only [pow_zero, one_smul] using
      hwd (hma ⟨algebraMap A At b.1, Ideal.mem_map_of_mem _ b.2⟩) h0

/-- Functorial restriction of a normal section from `Localization.Away s` to
`Localization.Away t` along `s ∣ t`. -/
noncomputable def restrictNormalOfDvd {A : Type*} [CommRing A] (I : Ideal A) {s t : A}
    (hdvd : s ∣ t)
    (φ : Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I)) :
    Ideal.map (algebraMap A (Localization.Away t)) I →ₗ[Localization.Away t]
      (Localization.Away t ⧸ Ideal.map (algebraMap A (Localization.Away t)) I) :=
  (exists_restrictNormalOfDvd I hdvd φ).choose

/-- Value of `restrictNormalOfDvd I hdvd φ` on the image of an element `a : I` in
`Localization.Away t`. -/
@[simp]
theorem restrictNormalOfDvd_algebraMap {A : Type*} [CommRing A] (I : Ideal A) {s t : A}
    (hdvd : s ∣ t)
    (φ : Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I)) (a : I) :
    restrictNormalOfDvd I hdvd φ
        ⟨algebraMap A (Localization.Away t) a.1, Ideal.mem_map_of_mem _ a.2⟩ =
      Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t)) I) (locAwayLiftOfDvd hdvd)
        (le_comap_locAwayLiftOfDvd I hdvd)
        (φ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩) :=
  (exists_restrictNormalOfDvd I hdvd φ).choose_spec a

/-- Value of `restrictNormalOfDvd I hdvd φ` on the image under `locAwayLiftOfDvd hdvd` of any
element `x` in the localized ideal on `Localization.Away s`. -/
@[simp]
theorem restrictNormalOfDvd_apply {A : Type*} [CommRing A] (I : Ideal A) {s t : A}
    (hdvd : s ∣ t)
    (φ : Ideal.map (algebraMap A (Localization.Away s)) I →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I))
    (x : Ideal.map (algebraMap A (Localization.Away s)) I) :
    restrictNormalOfDvd I hdvd φ
        ⟨locAwayLiftOfDvd hdvd x.1,
          (map_ideal_locAwayLiftOfDvd hdvd I) ▸ Ideal.mem_map_of_mem _ x.2⟩ =
      Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t)) I) (locAwayLiftOfDvd hdvd)
        (le_comap_locAwayLiftOfDvd I hdvd) (φ x) := by
  let As := Localization.Away s
  let At := Localization.Away t
  let Is := Ideal.map (algebraMap A As) I
  let It := Ideal.map (algebraMap A At) I
  let f : As →+* At := locAwayLiftOfDvd hdvd
  let qm : (As ⧸ Is) →+* (At ⧸ It) :=
    Ideal.quotientMap It f (le_comap_locAwayLiftOfDvd I hdvd)
  have hbase : ∀ a : I,
      restrictNormalOfDvd I hdvd φ ⟨algebraMap A At a.1, Ideal.mem_map_of_mem _ a.2⟩ =
        qm (φ ⟨algebraMap A As a.1, Ideal.mem_map_of_mem _ a.2⟩) :=
    restrictNormalOfDvd_algebraMap I hdvd φ
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) As).mp x.2
  have hx : x = (IsLocalization.Away.invSelf s : As) ^ m •
      (⟨algebraMap A As a, Ideal.mem_map_of_mem _ ha⟩ : Is) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    have h1 : (IsLocalization.Away.invSelf s : As) ^ m * algebraMap A As s ^ m = 1 := by
      rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
    have hmul' : x.1 * algebraMap A As s ^ m = algebraMap A As a := by
      simpa [map_pow] using hmul
    calc x.1 = x.1 * ((IsLocalization.Away.invSelf s : As) ^ m * algebraMap A As s ^ m) := by
          rw [h1, mul_one]
      _ = (IsLocalization.Away.invSelf s : As) ^ m * (x.1 * algebraMap A As s ^ m) := by ring
      _ = (IsLocalization.Away.invSelf s : As) ^ m * algebraMap A As a := by rw [hmul']
  have hfx_mem : f x.1 ∈ It := by
    dsimp only [f, It]
    rw [← map_ideal_locAwayLiftOfDvd hdvd I]
    exact Ideal.mem_map_of_mem (locAwayLiftOfDvd hdvd) x.2
  have hfx : (⟨f x.1, hfx_mem⟩ : It) =
      f ((IsLocalization.Away.invSelf s : As) ^ m) •
        (⟨algebraMap A At a, Ideal.mem_map_of_mem _ ha⟩ : It) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    have hx1 : x.1 = (IsLocalization.Away.invSelf s : As) ^ m * algebraMap A As a := by
      have := congrArg Subtype.val hx
      simpa [Submodule.coe_smul, smul_eq_mul] using this
    change f x.1 = f ((IsLocalization.Away.invSelf s : As) ^ m) * algebraMap A At a
    rw [hx1, map_mul, locAwayLiftOfDvd_algebraMap]
  change restrictNormalOfDvd I hdvd φ ⟨f x.1, hfx_mem⟩ = qm (φ x)
  rw [hfx, LinearMap.map_smul, hbase ⟨a, ha⟩, hx, LinearMap.map_smul]
  obtain ⟨b, hb⟩ :=
    Ideal.Quotient.mk_surjective (φ ⟨algebraMap A As a, Ideal.mem_map_of_mem _ ha⟩)
  rw [← hb]
  rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.algebraMap_eq, ← map_mul]
  change Ideal.Quotient.mk It (f ((IsLocalization.Away.invSelf s : As) ^ m)) *
      Ideal.Quotient.mk It (f b) =
    Ideal.Quotient.mk It (f ((IsLocalization.Away.invSelf s : As) ^ m * b))
  rw [map_mul, map_mul]

/-- Functoriality of restriction: restricting a global normal section `ν` to
`Localization.Away s` and then along `s ∣ t` agrees with restricting directly to
`Localization.Away t`. -/
theorem restrictNormalOfDvd_restrictNormalAway {A : Type*} [CommRing A] (I : Ideal A) {s t : A}
    (hdvd : s ∣ t) (ν : I →ₗ[A] (A ⧸ I)) :
    restrictNormalOfDvd I hdvd (restrictNormalAway I s ν) = restrictNormalAway I t ν :=
  normalAway_ext I t fun a ↦ by
    rw [restrictNormalOfDvd_algebraMap, restrictNormalAway_apply, restrictNormalAway_apply]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (ν a)
    rw [← hb]
    change Ideal.Quotient.mk _ (locAwayLiftOfDvd hdvd (algebraMap A (Localization.Away s) b)) =
      Ideal.Quotient.mk _ (algebraMap A (Localization.Away t) b)
    rw [locAwayLiftOfDvd_algebraMap]

/-- **Affine gluing of normal-module sections**: if `I ⊔ span(s) = ⊤` for a finite family
`s : ι → A`, then local sections `ν u` on `Localization.Away (s u)` agreeing on every overlap
`Localization.Away (s u * s v)` glue uniquely to a global section `ν : I →ₗ[A] (A ⧸ I)`. -/
theorem exists_unique_glue_normal {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    (I : Ideal A) (s : ι → A) (hcov : I ⊔ Ideal.span (Set.range s) = ⊤)
    (ν : ∀ u : ι,
      Ideal.map (algebraMap A (Localization.Away (s u))) I →ₗ[Localization.Away (s u)]
        (Localization.Away (s u) ⧸ Ideal.map (algebraMap A (Localization.Away (s u))) I))
    (hagree : ∀ u v : ι,
      restrictNormalOfDvd I (dvd_mul_right (s u) (s v)) (ν u) =
        restrictNormalOfDvd I (dvd_mul_left (s v) (s u)) (ν v)) :
    ∃! νg : I →ₗ[A] (A ⧸ I), ∀ u : ι, restrictNormalAway I (s u) νg = ν u := by
  classical
  cases nonempty_fintype ι
  have hmk_smul : ∀ (t c x : A),
      Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.Away t)) I)
          (algebraMap A (Localization.Away t) (c * x)) =
        algebraMap A (Localization.Away t) c •
          Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.Away t)) I)
            (algebraMap A (Localization.Away t) x) := fun t c x ↦ by
    rw [map_mul, map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have hzero_loc : ∀ z : A ⧸ I, (∀ u : ι, quotMapAway I (s u) z = 0) → z = 0 := by
    intro z hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hpow : ∀ u : ι, ∃ n : ℕ, s u ^ n * b ∈ I := fun u ↦ by
      have hmem : algebraMap A (Localization.Away (s u)) b ∈
          Ideal.map (algebraMap A (Localization.Away (s u))) I :=
        Ideal.Quotient.eq_zero_iff_mem.mp (hz u)
      obtain ⟨⟨⟨c, hc⟩, ⟨_, n, rfl⟩⟩, hmul⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (s u))
          (Localization.Away (s u))).mp hmem
      have heq : algebraMap A (Localization.Away (s u)) (s u ^ n * b) =
          algebraMap A (Localization.Away (s u)) c := by
        rw [map_mul, map_pow, mul_comm]; simpa [map_pow] using hmul
      rw [IsLocalization.eq_iff_exists (Submonoid.powers (s u))] at heq
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := heq
      refine ⟨k + n, ?_⟩
      dsimp only at hk
      rw [pow_add, mul_assoc, hk]
      exact Ideal.mul_mem_left I _ hc
    choose n hn using hpow
    let N : ℕ := Finset.univ.sup n
    obtain ⟨e, r, he, hsum⟩ := exists_partition_of_unity I s hcov (fun _ ↦ N)
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    have hb : b = e * b + ∑ u : ι, r u * (s u ^ N * b) := by
      have h1 := congrArg (· * b) hsum
      simp only [add_mul, Finset.sum_mul, one_mul, mul_assoc] at h1
      exact h1.symm
    rw [hb]
    refine Ideal.add_mem I (Ideal.mul_mem_right b I he) (Ideal.sum_mem I fun u _ ↦ ?_)
    have hle : n u ≤ N := Finset.le_sup (Finset.mem_univ u)
    refine Ideal.mul_mem_left I _ ?_
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_left I _ (hn u)
  have hex_val : ∀ x : I, ∃ y : A ⧸ I, ∀ u : ι,
      quotMapAway I (s u) y =
        ν u ⟨algebraMap A (Localization.Away (s u)) x.1, Ideal.mem_map_of_mem _ x.2⟩ := by
    intro x
    have hclear : ∀ u : ι, ∃ (k : ℕ) (a : A),
        Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.Away (s u))) I)
            (algebraMap A (Localization.Away (s u)) a) =
          algebraMap A (Localization.Away (s u)) (s u ^ k) •
            ν u ⟨algebraMap A (Localization.Away (s u)) x.1, Ideal.mem_map_of_mem _ x.2⟩ := by
      intro u
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
        (ν u ⟨algebraMap A (Localization.Away (s u)) x.1, Ideal.mem_map_of_mem _ x.2⟩)
      obtain ⟨k, a, hka⟩ := IsLocalization.Away.surj (s u) z
      refine ⟨k, a, ?_⟩
      rw [← hz, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, map_pow,
        mul_comm, hka]
    choose k a hka using hclear
    let K : ℕ := Finset.univ.sup k
    let a' : ι → A := fun u ↦ s u ^ (K - k u) * a u
    have hka' : ∀ u : ι,
        Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.Away (s u))) I)
            (algebraMap A (Localization.Away (s u)) (a' u)) =
          algebraMap A (Localization.Away (s u)) (s u ^ K) •
            ν u ⟨algebraMap A (Localization.Away (s u)) x.1, Ideal.mem_map_of_mem _ x.2⟩ := by
      intro u
      have hle : k u ≤ K := Finset.le_sup (Finset.mem_univ u)
      dsimp only [a']
      rw [hmk_smul, hka u, smul_smul, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
    have hpair : ∀ p : ι × ι, ∃ m : ℕ,
        (s p.1 * s p.2) ^ m * (s p.2 ^ K * a' p.1 - s p.1 ^ K * a' p.2) ∈ I := by
      rintro ⟨u, v⟩
      let Luv := Localization.Away (s u * s v)
      let Iuv := Ideal.map (algebraMap A Luv) I
      let qm_u := Ideal.quotientMap Iuv (locAwayLiftOfDvd (dvd_mul_right (s u) (s v)))
        (le_comap_locAwayLiftOfDvd I (dvd_mul_right (s u) (s v)))
      let qm_v := Ideal.quotientMap Iuv (locAwayLiftOfDvd (dvd_mul_left (s v) (s u)))
        (le_comap_locAwayLiftOfDvd I (dvd_mul_left (s v) (s u)))
      have heq_uv :
          qm_u (ν u ⟨algebraMap A (Localization.Away (s u)) x.1,
              Ideal.mem_map_of_mem _ x.2⟩) =
            qm_v (ν v ⟨algebraMap A (Localization.Away (s v)) x.1,
              Ideal.mem_map_of_mem _ x.2⟩) := by
        have h := LinearMap.congr_fun (hagree u v)
          ⟨algebraMap A Luv x.1, Ideal.mem_map_of_mem _ x.2⟩
        rw [restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap] at h
        exact h
      have h1 : Ideal.Quotient.mk Iuv (algebraMap A Luv (a' u)) =
          algebraMap A Luv (s u ^ K) •
            qm_u (ν u ⟨algebraMap A (Localization.Away (s u)) x.1,
              Ideal.mem_map_of_mem _ x.2⟩) := by
        have hmap := congrArg qm_u (hka' u)
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
          (ν u ⟨algebraMap A (Localization.Away (s u)) x.1, Ideal.mem_map_of_mem _ x.2⟩)
        rw [← hz] at hmap ⊢
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hmap
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
        change Ideal.Quotient.mk Iuv
            (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))
              (algebraMap A (Localization.Away (s u)) (a' u))) =
          Ideal.Quotient.mk Iuv
            (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))
              (algebraMap A (Localization.Away (s u)) (s u ^ K) * z)) at hmap
        rw [locAwayLiftOfDvd_algebraMap,
          map_mul (locAwayLiftOfDvd (dvd_mul_right (s u) (s v))),
          locAwayLiftOfDvd_algebraMap] at hmap
        change Ideal.Quotient.mk Iuv (algebraMap A Luv (a' u)) =
          Ideal.Quotient.mk Iuv (algebraMap A Luv (s u ^ K)) *
            Ideal.Quotient.mk Iuv (locAwayLiftOfDvd (dvd_mul_right (s u) (s v)) z)
        rw [← map_mul]; exact hmap
      have h2 : Ideal.Quotient.mk Iuv (algebraMap A Luv (a' v)) =
          algebraMap A Luv (s v ^ K) •
            qm_v (ν v ⟨algebraMap A (Localization.Away (s v)) x.1,
              Ideal.mem_map_of_mem _ x.2⟩) := by
        have hmap := congrArg qm_v (hka' v)
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
          (ν v ⟨algebraMap A (Localization.Away (s v)) x.1, Ideal.mem_map_of_mem _ x.2⟩)
        rw [← hz] at hmap ⊢
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at hmap
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
        change Ideal.Quotient.mk Iuv
            (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))
              (algebraMap A (Localization.Away (s v)) (a' v))) =
          Ideal.Quotient.mk Iuv
            (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))
              (algebraMap A (Localization.Away (s v)) (s v ^ K) * z)) at hmap
        rw [locAwayLiftOfDvd_algebraMap,
          map_mul (locAwayLiftOfDvd (dvd_mul_left (s v) (s u))),
          locAwayLiftOfDvd_algebraMap] at hmap
        change Ideal.Quotient.mk Iuv (algebraMap A Luv (a' v)) =
          Ideal.Quotient.mk Iuv (algebraMap A Luv (s v ^ K)) *
            Ideal.Quotient.mk Iuv (locAwayLiftOfDvd (dvd_mul_left (s v) (s u)) z)
        rw [← map_mul]; exact hmap
      have hmk_eq : Ideal.Quotient.mk Iuv (algebraMap A Luv (s v ^ K * a' u)) =
          Ideal.Quotient.mk Iuv (algebraMap A Luv (s u ^ K * a' v)) := by
        rw [hmk_smul (s u * s v) (s v ^ K) (a' u), hmk_smul (s u * s v) (s u ^ K) (a' v),
          h1, h2, heq_uv, smul_smul, smul_smul]
        congr 1
        exact mul_comm (algebraMap A Luv (s v ^ K)) (algebraMap A Luv (s u ^ K))
      have hmem : algebraMap A Luv (s v ^ K * a' u - s u ^ K * a' v) ∈ Iuv := by
        rw [map_sub]; exact Ideal.Quotient.eq.mp hmk_eq
      obtain ⟨⟨⟨c, hc⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (s u * s v)) Luv).mp hmem
      have heq : algebraMap A Luv ((s u * s v) ^ m * (s v ^ K * a' u - s u ^ K * a' v)) =
          algebraMap A Luv c := by
        rw [map_mul, map_pow, mul_comm]; simpa [map_pow] using hmul
      rw [IsLocalization.eq_iff_exists (Submonoid.powers (s u * s v))] at heq
      obtain ⟨⟨_, k', rfl⟩, hk'⟩ := heq
      refine ⟨k' + m, ?_⟩
      dsimp only at hk'
      rw [pow_add, mul_assoc, hk']
      exact Ideal.mul_mem_left I _ hc
    choose m hm using hpair
    let M : ℕ := Finset.univ.sup m
    let N : ℕ := K + M
    let b : ι → A := fun u ↦ s u ^ M * a' u
    have hcompat : ∀ u v : ι, s v ^ N * b u - s u ^ N * b v ∈ I := fun u v ↦ by
      have hle : m (u, v) ≤ M := Finset.le_sup (Finset.mem_univ (u, v))
      have hpow : (s u * s v) ^ (M - m (u, v)) * (s u * s v) ^ m (u, v) = (s u * s v) ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have heq : s v ^ N * b u - s u ^ N * b v =
          (s u * s v) ^ (M - m (u, v)) *
            ((s u * s v) ^ m (u, v) * (s v ^ K * a' u - s u ^ K * a' v)) := by
        dsimp only [b, N]
        rw [← mul_assoc ((s u * s v) ^ (M - m (u, v))), hpow, mul_pow, pow_add, pow_add]
        ring
      rw [heq]
      exact Ideal.mul_mem_left I _ (hm (u, v))
    obtain ⟨e, r, he, hsum⟩ := exists_partition_of_unity I s hcov (fun _ ↦ N)
    let y₀ : A := ∑ v : ι, r v * b v
    refine ⟨Ideal.Quotient.mk I y₀, fun u ↦ ?_⟩
    have hdiff : s u ^ N * y₀ - b u ∈ I := by
      have heq : s u ^ N * y₀ - b u =
          ∑ v : ι, r v * (s u ^ N * b v - s v ^ N * b u) - e * b u := by
        dsimp only [y₀]
        have h1 : (e + ∑ v : ι, r v * s v ^ N) * b u = b u := by rw [hsum, one_mul]
        have hsum1 : ∑ v : ι, r v * (s u ^ N * b v) = ∑ v : ι, s u ^ N * (r v * b v) :=
          Finset.sum_congr rfl fun v _ ↦ by ring
        have hsum2 : ∑ v : ι, r v * (s v ^ N * b u) = ∑ v : ι, r v * s v ^ N * b u :=
          Finset.sum_congr rfl fun v _ ↦ by ring
        calc s u ^ N * ∑ v : ι, r v * b v - b u
            = ∑ v : ι, s u ^ N * (r v * b v) - (e + ∑ v : ι, r v * s v ^ N) * b u := by
              rw [Finset.mul_sum, h1]
          _ = ∑ v : ι, r v * (s u ^ N * b v) -
                (e * b u + ∑ v : ι, r v * (s v ^ N * b u)) := by
              rw [hsum1, add_mul, Finset.sum_mul, hsum2]
          _ = ∑ v : ι, r v * (s u ^ N * b v - s v ^ N * b u) - e * b u := by
              simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq]
      exact Ideal.sub_mem I
        (Ideal.sum_mem I fun v _ ↦ Ideal.mul_mem_left I _ (hcompat v u))
        (Ideal.mul_mem_right _ I he)
    let Lu := Localization.Away (s u)
    let Iu := Ideal.map (algebraMap A Lu) I
    have hmk_b : Ideal.Quotient.mk Iu (algebraMap A Lu (s u ^ N * y₀)) =
        Ideal.Quotient.mk Iu (algebraMap A Lu (b u)) :=
      Ideal.Quotient.eq.mpr (by rw [← map_sub]; exact Ideal.mem_map_of_mem _ hdiff)
    have hmk_bu : Ideal.Quotient.mk Iu (algebraMap A Lu (b u)) =
        algebraMap A Lu (s u ^ N) •
          ν u ⟨algebraMap A Lu x.1, Ideal.mem_map_of_mem _ x.2⟩ := by
      dsimp only [b, N]
      rw [hmk_smul, hka' u, smul_smul, ← map_mul, ← pow_add, add_comm]
    rw [hmk_smul, ← quotMapAway_mk, hmk_bu] at hmk_b
    have hcancel :
        (IsLocalization.Away.invSelf (s u) : Lu) ^ N * algebraMap A Lu (s u ^ N) = 1 := by
      rw [map_pow, ← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
    have hsmul := congrArg
      (fun z : Lu ⧸ Iu ↦ (IsLocalization.Away.invSelf (s u) : Lu) ^ N • z) hmk_b
    rw [smul_smul, smul_smul, hcancel, one_smul, one_smul] at hsmul
    exact hsmul
  choose y hy using hex_val
  let νg : I →ₗ[A] (A ⧸ I) :=
    { toFun := y
      map_add' := fun x₁ x₂ ↦ sub_eq_zero.mp (hzero_loc _ fun u ↦ by
        rw [map_sub, map_add, hy (x₁ + x₂) u, hy x₁ u, hy x₂ u]
        have harg : (⟨algebraMap A (Localization.Away (s u)) (x₁ + x₂).1,
              Ideal.mem_map_of_mem _ (x₁ + x₂).2⟩ :
              Ideal.map (algebraMap A (Localization.Away (s u))) I) =
            ⟨algebraMap A (Localization.Away (s u)) x₁.1, Ideal.mem_map_of_mem _ x₁.2⟩ +
              ⟨algebraMap A (Localization.Away (s u)) x₂.1, Ideal.mem_map_of_mem _ x₂.2⟩ :=
          Subtype.ext (map_add _ _ _)
        rw [harg, map_add, sub_self])
      map_smul' := fun c x ↦ sub_eq_zero.mp (hzero_loc _ fun u ↦ by
        simp only [RingHom.id_apply]
        rw [map_sub, hy (c • x) u, quotMapAway_smul, hy x u]
        have harg : (⟨algebraMap A (Localization.Away (s u)) (c • x).1,
              Ideal.mem_map_of_mem _ (c • x).2⟩ :
              Ideal.map (algebraMap A (Localization.Away (s u))) I) =
            algebraMap A (Localization.Away (s u)) c •
              ⟨algebraMap A (Localization.Away (s u)) x.1, Ideal.mem_map_of_mem _ x.2⟩ :=
          Subtype.ext (map_mul _ _ _)
        rw [harg, LinearMap.map_smul, sub_self]) }
  refine ⟨νg, fun u ↦ normalAway_ext I (s u) fun a ↦ by
    rw [restrictNormalAway_apply]; exact hy a u, fun ν' hν' ↦ ?_⟩
  ext x
  apply sub_eq_zero.mp
  refine hzero_loc _ fun u ↦ ?_
  rw [map_sub, ← restrictNormalAway_apply I (s u) ν' x, hν' u]
  change (ν u) _ - quotMapAway I (s u) (y x) = 0
  rw [← hy x u, sub_self]

/-- Under standard Lean axioms, non-vacuity witness for `exists_unique_glue_normal` on the
nontrivial ring `ℤ` with
`I = Ideal.span {(2 : ℤ)}` and cover `s = ![3, 5]`: the cover satisfies
`I ⊔ Ideal.span (Set.range s) = ⊤` and there is a nonzero normal section `ν : I →ₗ[ℤ] (ℤ ⧸ I)`
whose restrictions agree on overlaps and uniquely glue back to `ν`. -/
theorem exists_unique_glue_normal_nontrivial_witness :
    let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let s : Fin 2 → ℤ := ![3, 5]
    Nontrivial ℤ ∧ I ⊔ Ideal.span (Set.range s) = ⊤ ∧
      ∃ ν : I →ₗ[ℤ] (ℤ ⧸ I), ν ≠ 0 ∧
        (∀ u v : Fin 2,
          restrictNormalOfDvd I (dvd_mul_right (s u) (s v)) (restrictNormalAway I (s u) ν) =
            restrictNormalOfDvd I (dvd_mul_left (s v) (s u)) (restrictNormalAway I (s v) ν)) ∧
        (∀ ν' : I →ₗ[ℤ] (ℤ ⧸ I),
          (∀ u : Fin 2, restrictNormalAway I (s u) ν' = restrictNormalAway I (s u) ν) ↔
            ν' = ν) := by
  intro I s
  have hcov : I ⊔ Ideal.span (Set.range s) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr <| Submodule.mem_sup.mpr
      ⟨-2, I.neg_mem (Ideal.subset_span rfl),
        3, Ideal.subset_span ⟨0, rfl⟩, by norm_num⟩
  have hdvd : ∀ x : I, (2 : ℤ) ∣ x.1 := fun x ↦ Ideal.mem_span_singleton.mp x.2
  let ν : I →ₗ[ℤ] (ℤ ⧸ I) :=
    { toFun := fun x ↦ Ideal.Quotient.mk I (x.1 / 2)
      map_add' := fun x y ↦ by
        obtain ⟨a, ha⟩ := hdvd x
        obtain ⟨b, hb⟩ := hdvd y
        change Ideal.Quotient.mk I ((x.1 + y.1) / 2) =
          Ideal.Quotient.mk I (x.1 / 2) + Ideal.Quotient.mk I (y.1 / 2)
        rw [← map_add, ha, hb, show 2 * a + 2 * b = 2 * (a + b) by ring,
          Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
          Int.mul_ediv_cancel_left _ (by decide)]
      map_smul' := fun c x ↦ by
        obtain ⟨a, ha⟩ := hdvd x
        simp only [RingHom.id_apply]
        change Ideal.Quotient.mk I ((c * x.1) / 2) = c • Ideal.Quotient.mk I (x.1 / 2)
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ha,
          show c * (2 * a) = 2 * (c * a) by ring, Int.mul_ediv_cancel_left _ (by decide),
          Int.mul_ediv_cancel_left _ (by decide)] }
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h1 : Ideal.Quotient.mk I (1 : ℤ) = 0 := by
      have h2 := LinearMap.congr_fun h0 ⟨2, Ideal.subset_span rfl⟩
      simpa [ν] using h2
    have hd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    omega
  have hagree : ∀ u v : Fin 2,
      restrictNormalOfDvd I (dvd_mul_right (s u) (s v)) (restrictNormalAway I (s u) ν) =
        restrictNormalOfDvd I (dvd_mul_left (s v) (s u)) (restrictNormalAway I (s v) ν) :=
    fun u v ↦ by
      rw [restrictNormalOfDvd_restrictNormalAway, restrictNormalOfDvd_restrictNormalAway]
  obtain ⟨νg, _, huniq⟩ :=
    exists_unique_glue_normal I s hcov (fun u ↦ restrictNormalAway I (s u) ν) hagree
  have hν_eq : ν = νg := huniq ν (fun _ ↦ rfl)
  exact ⟨inferInstance, hcov, ν, hν_ne, hagree,
    fun ν' ↦ ⟨fun h' ↦ (huniq ν' h').trans hν_eq.symm, fun h' _ ↦ h' ▸ rfl⟩⟩

end NormalSheafGluing

end AlgebraicGeometry
