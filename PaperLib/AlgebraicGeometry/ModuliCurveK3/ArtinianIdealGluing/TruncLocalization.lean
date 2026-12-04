module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianFlatLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalGluing

/-!
# Localization Equivalences and Denominator Clearing on `TruncPoly`

Provides localization ring equivalences and denominator-clearing characterizations for ideals
and quotients over `TruncPoly A n = A[ε] / (ε ^ (n + 1))` and `Localization.Away`:

1. **Localization ring equivalences**: `locAwayDvdEquiv`, `locAwayRingEquiv`, and `truncMapEquiv`.
2. **Ideal extension & surjectivity**: `mem_map_away_iff_of_isLoc`, `mem_map_truncMap_away_iff`,
   `truncMap_away_surj`, `mem_map_truncMap_locAwayLiftOfDvd_iff`, `quot_dvd_surj`, and
   `quot_dvd_ker`.
3. **Functoriality of normal-sheaf restrictions**: `locAwayLiftOfDvd_comp`,
   `restrictNormalOfDvd_comp`, `restrictNormalOfDvd_add`, `restrictNormalOfDvd_sub`, and
   `restrictNormalOfDvd_smul_algebraMap`.

## Main declarations

* `AlgebraicGeometry.locAwayDvdEquiv`, `AlgebraicGeometry.locAwayDvdEquiv_algebraMap`,
  `AlgebraicGeometry.locAwayRingEquiv`, `AlgebraicGeometry.locAwayRingEquiv_algebraMap`,
  `AlgebraicGeometry.truncMapEquiv`, `AlgebraicGeometry.truncMapEquiv_apply`.
* `AlgebraicGeometry.mem_map_away_iff_of_isLoc`, `AlgebraicGeometry.mem_map_truncMap_away_iff`,
  `AlgebraicGeometry.truncMap_away_surj`, `AlgebraicGeometry.mem_map_truncMap_locAwayLiftOfDvd_iff`,
  `AlgebraicGeometry.quot_dvd_surj`, `AlgebraicGeometry.quot_dvd_ker`.
* `AlgebraicGeometry.locAwayLiftOfDvd_comp`, `AlgebraicGeometry.restrictNormalOfDvd_comp`,
  `AlgebraicGeometry.restrictNormalOfDvd_add`, `AlgebraicGeometry.restrictNormalOfDvd_sub`,
  `AlgebraicGeometry.restrictNormalOfDvd_smul_algebraMap`.
-/

@[expose] public section

namespace AlgebraicGeometry

section TruncPolyLocalization

/-- Canonical ring isomorphism `Localization.Away (algebraMap A (Away s) q) ≃+* Localization.Away t`
whenever `t = s * q`. -/
noncomputable def locAwayDvdEquiv {A : Type*} [CommRing A] {s t : A} (q : A) (ht : t = s * q) :
    Localization.Away (algebraMap A (Localization.Away s) q) ≃+* Localization.Away t := by
  let B := Localization.Away s
  let qB : B := algebraMap A B q
  let C := Localization.Away qB
  let D := Localization.Away t
  have hunit_q : IsUnit (algebraMap A D q) :=
    isUnit_of_mul_isUnit_right (x := algebraMap A D s) (by
      rw [← map_mul, ← ht]; exact IsLocalization.Away.algebraMap_isUnit t)
  let φ : B →+* D := locAwayLiftOfDvd ⟨q, ht⟩
  have hφq : IsUnit (φ qB) := by
    change IsUnit (φ (algebraMap A B q))
    rw [locAwayLiftOfDvd_algebraMap]
    exact hunit_q
  let fwd : C →+* D := IsLocalization.Away.lift qB hφq
  let ψBase : A →+* C := (algebraMap B C).comp (algebraMap A B)
  have hunit_t : IsUnit (ψBase t) := by
    rw [ht, map_mul]
    exact ((IsLocalization.Away.algebraMap_isUnit s).map (algebraMap B C)).mul
      (IsLocalization.Away.algebraMap_isUnit qB)
  let bwd : D →+* C := IsLocalization.Away.lift t hunit_t
  have hfwd_B : ∀ b : B, fwd (algebraMap B C b) = φ b := fun b ↦
    IsLocalization.Away.lift_eq qB hφq b
  have hfwd_A : ∀ x : A, fwd (algebraMap B C (algebraMap A B x)) = algebraMap A D x := fun x ↦ by
    rw [hfwd_B, locAwayLiftOfDvd_algebraMap]
  have hbwd_A : ∀ x : A, bwd (algebraMap A D x) = algebraMap B C (algebraMap A B x) := fun x ↦
    IsLocalization.Away.lift_eq t hunit_t x
  have hleft : bwd.comp fwd = RingHom.id C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers qB)
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hfwd_A, hbwd_A]
  have hright : fwd.comp bwd = RingHom.id D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hbwd_A, hfwd_A]
  exact RingEquiv.ofRingHom fwd bwd hright hleft

@[simp]
theorem locAwayDvdEquiv_algebraMap {A : Type*} [CommRing A] {s t : A} (q : A) (ht : t = s * q)
    (b : Localization.Away s) :
    locAwayDvdEquiv q ht (algebraMap (Localization.Away s) _ b) = locAwayLiftOfDvd ⟨q, ht⟩ b := by
  simp only [locAwayDvdEquiv, RingEquiv.ofRingHom_apply, IsLocalization.Away.lift_eq]

/-- Functorial ring isomorphism `Localization.Away s ≃+* Localization.Away (e s)` induced by a
ring isomorphism `e : R₁ ≃+* R₂`. -/
noncomputable def locAwayRingEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (s : R₁) :
    Localization.Away s ≃+* Localization.Away (e s) :=
  RingEquiv.ofRingHom
    (IsLocalization.Away.lift s
      (show IsUnit (((algebraMap R₂ (Localization.Away (e s))).comp e.toRingHom) s) from
        IsLocalization.Away.algebraMap_isUnit (e s)))
    (IsLocalization.Away.lift (e s)
      (show IsUnit (((algebraMap R₁ (Localization.Away s)).comp e.symm.toRingHom) (e s)) by
        change IsUnit (algebraMap R₁ (Localization.Away s) (e.symm (e s)))
        rw [e.symm_apply_apply]
        exact IsLocalization.Away.algebraMap_isUnit s))
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (e s))
      ext y
      simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.apply_symm_apply])
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      ext x
      simp only [RingHom.comp_apply, RingHom.id_apply, IsLocalization.Away.lift_eq,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply])

@[simp]
theorem locAwayRingEquiv_algebraMap {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (s x : R₁) :
    locAwayRingEquiv e s (algebraMap R₁ (Localization.Away s) x) =
      algebraMap R₂ (Localization.Away (e s)) (e x) := by
  simp only [locAwayRingEquiv, RingEquiv.ofRingHom_apply, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- Ring isomorphism `TruncPoly R₁ n ≃+* TruncPoly R₂ n` induced by `e : R₁ ≃+* R₂`. -/
noncomputable def truncMapEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (n : ℕ) : TruncPoly R₁ n ≃+* TruncPoly R₂ n :=
  RingEquiv.ofRingHom (truncMap e.toRingHom n) (truncMap e.symm.toRingHom n)
    (RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, ← truncMap_comp, RingHom.id_apply]
      have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id R₂ :=
        RingHom.ext e.apply_symm_apply
      rw [h, truncMap_id])
    (RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, ← truncMap_comp, RingHom.id_apply]
      have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id R₁ :=
        RingHom.ext e.symm_apply_apply
      rw [h, truncMap_id])

@[simp]
theorem truncMapEquiv_apply {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (n : ℕ) (x : TruncPoly R₁ n) :
    truncMapEquiv e n x = truncMap e.toRingHom n x :=
  rfl

private theorem mem_map_ringEquiv_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) (J : Ideal R₁) (x : R₁) :
    e.toRingHom x ∈ Ideal.map e.toRingHom J ↔ x ∈ J := by
  constructor
  · intro hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
    exact (e.injective hyx) ▸ hy
  · intro hx
    exact Ideal.mem_map_of_mem e.toRingHom hx

/-- Membership in the extension of an ideal `J ⊆ R` to an `IsLocalization.Away r` algebra `S`
is equivalent to clearing a power of `r` into `J`. -/
theorem mem_map_away_iff_of_isLoc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (J : Ideal R) (x : R) :
    algebraMap R S x ∈ Ideal.map (algebraMap R S) J ↔ ∃ k : ℕ, r ^ k * x ∈ J := by
  constructor
  · intro hx
    obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r) S).mp hx
    have heq : algebraMap R S (r ^ m * x) = algebraMap R S a := by
      rw [map_mul, map_pow, mul_comm]; simpa [map_pow] using hmul
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r) S).mp heq
    dsimp only at hk
    refine ⟨k + m, ?_⟩
    rw [pow_add, mul_assoc, hk]
    exact Ideal.mul_mem_left J _ ha
  · rintro ⟨k, hk⟩
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := S) r).pow k
    have hmul : algebraMap R S (r ^ k * x) ∈ Ideal.map (algebraMap R S) J :=
      Ideal.mem_map_of_mem _ hk
    rw [map_mul, map_pow, ← hu] at hmul
    have hinv := Ideal.mul_mem_left _ (u⁻¹ : Sˣ).1 hmul
    simpa [← mul_assoc] using hinv

private theorem away_surj_of_isLoc {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (y : S) :
    ∃ (k : ℕ) (x : R), algebraMap R S x = algebraMap R S (r ^ k) * y := by
  obtain ⟨k, x, hkx⟩ := IsLocalization.Away.surj r y
  exact ⟨k, x, by rw [map_pow, mul_comm, hkx]⟩

/-- Membership in the extension of an ideal `J ⊆ TruncPoly A n` to `TruncPoly (Away s) n`. -/
theorem mem_map_truncMap_away_iff {A : Type*} [CommRing A] (s : A) (n : ℕ)
    (J : Ideal (TruncPoly A n)) (x : TruncPoly A n) :
    truncMap (algebraMap A (Localization.Away s)) n x ∈
        Ideal.map (truncMap (algebraMap A (Localization.Away s)) n) J ↔
      ∃ k : ℕ, truncC A n s ^ k * x ∈ J :=
  @mem_map_away_iff_of_isLoc (TruncPoly A n) (TruncPoly (Localization.Away s) n) _ _
    (truncMap (algebraMap A (Localization.Away s)) n).toAlgebra
    (truncC A n s) (isLocalization_truncPoly_away s n) J x

/-- Denominator clearing for elements of `TruncPoly (Localization.Away s) n`: multiplying by a
sufficiently high power of `s` lifts any element into the image of `TruncPoly A n`. -/
theorem truncMap_away_surj {A : Type*} [CommRing A] (s : A) (n : ℕ)
    (y : TruncPoly (Localization.Away s) n) :
    ∃ (k : ℕ) (x : TruncPoly A n),
      truncMap (algebraMap A (Localization.Away s)) n x =
        truncC (Localization.Away s) n (algebraMap A (Localization.Away s) s) ^ k * y := by
  obtain ⟨k, x, hkx⟩ := @away_surj_of_isLoc (TruncPoly A n) (TruncPoly (Localization.Away s) n) _ _
    (truncMap (algebraMap A (Localization.Away s)) n).toAlgebra
    (truncC A n s) (isLocalization_truncPoly_away s n) y
  refine ⟨k, x, ?_⟩
  change truncMap (algebraMap A (Localization.Away s)) n x =
    truncMap (algebraMap A (Localization.Away s)) n (truncC A n s ^ k) * y at hkx
  simpa [map_pow, truncMap_truncC] using hkx

/-- Membership in the extension of an ideal `J ⊆ TruncPoly (Away s) n` along `s ∣ t`. -/
theorem mem_map_truncMap_locAwayLiftOfDvd_iff {A : Type*} [CommRing A] {s t : A} (q : A)
    (ht : t = s * q) (n : ℕ) (J : Ideal (TruncPoly (Localization.Away s) n))
    (x : TruncPoly (Localization.Away s) n) :
    truncMap (locAwayLiftOfDvd ⟨q, ht⟩) n x ∈
        Ideal.map (truncMap (locAwayLiftOfDvd ⟨q, ht⟩) n) J ↔
      ∃ k : ℕ,
        truncC (Localization.Away s) n (algebraMap A (Localization.Away s) q) ^ k * x ∈ J := by
  let qS := algebraMap A (Localization.Away s) q
  let e := locAwayDvdEquiv q ht
  have hcomp : locAwayLiftOfDvd ⟨q, ht⟩ =
      e.toRingHom.comp (algebraMap (Localization.Away s) (Localization.Away qS)) := by
    ext b; exact (locAwayDvdEquiv_algebraMap q ht b).symm
  have htm : truncMap (locAwayLiftOfDvd ⟨q, ht⟩) n =
      (truncMapEquiv e n).toRingHom.comp
        (truncMap (algebraMap (Localization.Away s) (Localization.Away qS)) n) :=
    RingHom.ext fun z ↦ by rw [hcomp, truncMap_comp]; rfl
  rw [htm, RingHom.comp_apply, ← Ideal.map_map, mem_map_ringEquiv_iff]
  exact mem_map_truncMap_away_iff qS n J x

/-- Denominator clearing on localized quotients along `t = s * q`: multiplying by `q ^ k` lifts
any element of `Away t ⧸ I₀_t` into the image of `Away s ⧸ I₀_s`. -/
theorem quot_dvd_surj {A : Type*} [CommRing A] (I₀ : Ideal A) {s t : A} (q : A)
    (ht : t = s * q)
    (y : Localization.Away t ⧸ Ideal.map (algebraMap A (Localization.Away t)) I₀) :
    ∃ (k : ℕ) (z : Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I₀),
      Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t)) I₀)
          (locAwayLiftOfDvd ⟨q, ht⟩) (le_comap_locAwayLiftOfDvd I₀ ⟨q, ht⟩) z =
        algebraMap A (Localization.Away t) (q ^ k) • y := by
  let As := Localization.Away s
  let At := Localization.Away t
  let qS : As := algebraMap A As q
  let e := locAwayDvdEquiv q ht
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨k, a, hka⟩ := IsLocalization.Away.surj qS (e.symm b)
  refine ⟨k, Ideal.Quotient.mk _ a, ?_⟩
  rw [Ideal.quotientMap_mk, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  congr 1
  have h1 := congrArg e hka
  rw [map_mul, map_pow, e.apply_symm_apply, locAwayDvdEquiv_algebraMap,
    locAwayDvdEquiv_algebraMap, locAwayLiftOfDvd_algebraMap] at h1
  rw [map_pow, mul_comm, h1]

/-- Kernel characterization on localized quotients along `t = s * q`: elements vanishing in
`Away t ⧸ I₀_t` are annihilated by a power of `q` in `Away s ⧸ I₀_s`. -/
theorem quot_dvd_ker {A : Type*} [CommRing A] (I₀ : Ideal A) {s t : A} (q : A)
    (ht : t = s * q)
    (z : Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I₀)
    (hz : Ideal.quotientMap (Ideal.map (algebraMap A (Localization.Away t)) I₀)
      (locAwayLiftOfDvd ⟨q, ht⟩) (le_comap_locAwayLiftOfDvd I₀ ⟨q, ht⟩) z = 0) :
    ∃ k : ℕ, algebraMap A (Localization.Away s) (q ^ k) • z = 0 := by
  let As := Localization.Away s
  let qS : As := algebraMap A As q
  let e := locAwayDvdEquiv q ht
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
  rw [← map_ideal_locAwayLiftOfDvd ⟨q, ht⟩ I₀] at hz
  have hcomp : locAwayLiftOfDvd ⟨q, ht⟩ =
      e.toRingHom.comp (algebraMap As (Localization.Away qS)) := by
    ext b; exact (locAwayDvdEquiv_algebraMap q ht b).symm
  rw [hcomp, RingHom.comp_apply, ← Ideal.map_map, mem_map_ringEquiv_iff] at hz
  obtain ⟨k, hk⟩ := (mem_map_away_iff_of_isLoc qS _ a).mp hz
  refine ⟨k, ?_⟩
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    map_pow]
  exact hk

/-- Composition functoriality of `locAwayLiftOfDvd` along `s ∣ t ∣ u`. -/
theorem locAwayLiftOfDvd_comp {A : Type*} [CommRing A] {s t u : A}
    (h1 : s ∣ t) (h2 : t ∣ u) :
    (locAwayLiftOfDvd h2).comp (locAwayLiftOfDvd h1) = locAwayLiftOfDvd (h1.trans h2) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext x
  simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]

/-- Composition functoriality of `restrictNormalOfDvd` along `s ∣ t ∣ u`. -/
theorem restrictNormalOfDvd_comp {A : Type*} [CommRing A] (I₀ : Ideal A) {s t u : A}
    (h1 : s ∣ t) (h2 : t ∣ u)
    (φ : Ideal.map (algebraMap A (Localization.Away s)) I₀ →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I₀)) :
    restrictNormalOfDvd I₀ h2 (restrictNormalOfDvd I₀ h1 φ) =
      restrictNormalOfDvd I₀ (h1.trans h2) φ := by
  apply normalAway_ext I₀ u
  intro a
  rw [restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap,
    restrictNormalOfDvd_algebraMap]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
    (φ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩)
  rw [← hb, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  congr 1
  exact RingHom.congr_fun (locAwayLiftOfDvd_comp h1 h2) b

/-- Additivity of `restrictNormalOfDvd`. -/
theorem restrictNormalOfDvd_add {A : Type*} [CommRing A] (I₀ : Ideal A) {s t : A}
    (hdvd : s ∣ t)
    (φ₁ φ₂ : Ideal.map (algebraMap A (Localization.Away s)) I₀ →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I₀)) :
    restrictNormalOfDvd I₀ hdvd (φ₁ + φ₂) =
      restrictNormalOfDvd I₀ hdvd φ₁ + restrictNormalOfDvd I₀ hdvd φ₂ :=
  normalAway_ext I₀ t fun a ↦ by
    rw [LinearMap.add_apply, restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap,
      restrictNormalOfDvd_algebraMap, LinearMap.add_apply, map_add]

/-- Subtractivity of `restrictNormalOfDvd`. -/
theorem restrictNormalOfDvd_sub {A : Type*} [CommRing A] (I₀ : Ideal A) {s t : A}
    (hdvd : s ∣ t)
    (φ₁ φ₂ : Ideal.map (algebraMap A (Localization.Away s)) I₀ →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I₀)) :
    restrictNormalOfDvd I₀ hdvd (φ₁ - φ₂) =
      restrictNormalOfDvd I₀ hdvd φ₁ - restrictNormalOfDvd I₀ hdvd φ₂ :=
  normalAway_ext I₀ t fun a ↦ by
    rw [LinearMap.sub_apply, restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap,
      restrictNormalOfDvd_algebraMap, LinearMap.sub_apply, map_sub]

/-- Compatibility of `restrictNormalOfDvd` with scalar multiplication by elements of `A`. -/
theorem restrictNormalOfDvd_smul_algebraMap {A : Type*} [CommRing A] (I₀ : Ideal A) {s t : A}
    (hdvd : s ∣ t) (c : A)
    (φ : Ideal.map (algebraMap A (Localization.Away s)) I₀ →ₗ[Localization.Away s]
      (Localization.Away s ⧸ Ideal.map (algebraMap A (Localization.Away s)) I₀)) :
    restrictNormalOfDvd I₀ hdvd (algebraMap A (Localization.Away s) c • φ) =
      algebraMap A (Localization.Away t) c • restrictNormalOfDvd I₀ hdvd φ :=
  normalAway_ext I₀ t fun a ↦ by
    rw [LinearMap.smul_apply, restrictNormalOfDvd_algebraMap, restrictNormalOfDvd_algebraMap,
      LinearMap.smul_apply]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective
      (φ ⟨algebraMap A (Localization.Away s) a.1, Ideal.mem_map_of_mem _ a.2⟩)
    rw [← hb, Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      ← map_mul, map_mul, locAwayLiftOfDvd_algebraMap]

end TruncPolyLocalization

end AlgebraicGeometry
