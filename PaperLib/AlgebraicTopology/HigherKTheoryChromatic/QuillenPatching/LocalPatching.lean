module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenPatching.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenPatching.ZariskiGluing

/-!
# Matrix Quillen Patching Theorem (Prime-Local to Global)

Denominator clearing from `Localization.AtPrime 𝔪` to a principal open `Localization.Away t`
(`t ∉ 𝔪`) and the main **Matrix Quillen Patching Theorem** (Quillen 1976, *Invent. Math.* 36):
if `E ∈ M_m(A[X])` is locally (at every maximal ideal `𝔪` of `A`) conjugate in `GL_m(A_𝔪[X])` to
`(constAtZero A_𝔪).mapMatrix E_𝔪`, then `E` is globally conjugate in `GL_m(A[X])` to
`(constAtZero A).mapMatrix E`.

## Main declarations

- `Matrix.exists_gl_conj_eq_const_of_local`: Matrix Quillen Patching Theorem.
- `Matrix.exists_nonconstant_gl_conj_constAtZero_int`: concrete `2 × 2` non-constant polynomial
  matrix conjugation example over `Polynomial ℤ`.
-/

public section

noncomputable section

universe u

namespace Matrix

section LocalPatchingHelpers

private theorem mapMatrix_mul {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M N : Matrix (Fin m) (Fin m) R) :
    f.mapMatrix (M * N) = f.mapMatrix M * f.mapMatrix N :=
  map_mul f.mapMatrix M N

private theorem mapMatrix_sub {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (M N : Matrix (Fin m) (Fin m) R) :
    f.mapMatrix (M - N) = f.mapMatrix M - f.mapMatrix N :=
  map_sub f.mapMatrix M N

private theorem mapMatrix_one {R S : Type u} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) :
    f.mapMatrix (1 : Matrix (Fin m) (Fin m) R) = 1 :=
  map_one f.mapMatrix

private theorem mapMatrix_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {m : ℕ} (g : S →+* T) (f : R →+* S) (M : Matrix (Fin m) (Fin m) R) :
    (g.comp f).mapMatrix M = g.mapMatrix (f.mapMatrix M) :=
  Matrix.ext fun _ _ ↦ rfl

private theorem mapMatrix_id {R : Type u} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    (RingHom.id R).mapMatrix M = M :=
  Matrix.ext fun _ _ ↦ rfl

private theorem away_lift_comp {A B : Type u} [CommRing A] [CommRing B] (s : A)
    (g : A →+* B) (hg : IsUnit (g s)) :
    (IsLocalization.Away.lift s (g := g) hg).comp (algebraMap A (Localization.Away s)) = g :=
  RingHom.ext fun a ↦ IsLocalization.Away.lift_eq s hg a

private theorem away_mul_isUnit_left {A : Type u} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) a) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * b)) (a * b)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem away_mul_isUnit_right {A : Type u} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) b) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * b)) (a * b)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

private theorem clear_denom_atPrime_matrix {A : Type u} [CommRing A]
    (𝔪 : Ideal A) [𝔪.IsPrime] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (Polynomial (Localization.AtPrime 𝔪))) :
    ∃ (s : A) (hs : s ∉ 𝔪) (M' : Matrix (Fin m) (Fin m) (Polynomial (Localization.Away s))),
      (Polynomial.mapRingHom (IsLocalization.Away.lift s
        (g := algebraMap A (Localization.AtPrime 𝔪))
        (IsLocalization.map_units (Localization.AtPrime 𝔪) (⟨s, hs⟩ : 𝔪.primeCompl)))).mapMatrix
        M' = M := by
  let Aₘ := Localization.AtPrime 𝔪
  let ι := algebraMap A Aₘ
  have hcoeff : ∀ (i j : Fin m) (d : ℕ), ∃ (r : A) (u : 𝔪.primeCompl),
      (M i j).coeff d * ι u.1 = ι r := fun i j d ↦ by
    obtain ⟨⟨r, u⟩, hu⟩ := IsLocalization.surj 𝔪.primeCompl ((M i j).coeff d)
    exact ⟨r, u, hu⟩
  choose r u hu using hcoeff
  let S_idx : Finset (Fin m × Fin m × ℕ) :=
    Finset.univ.biUnion fun i : Fin m ↦
      Finset.univ.biUnion fun j : Fin m ↦
        (M i j).support.image fun d ↦ (i, j, d)
  let s : A := ∏ p ∈ S_idx, (u p.1 p.2.1 p.2.2).1
  have hs : s ∉ 𝔪 := by
    change s ∈ 𝔪.primeCompl
    exact 𝔪.primeCompl.prod_mem fun p _ ↦ (u p.1 p.2.1 p.2.2).2
  let As := Localization.Away s
  let f : As →+* Aₘ := IsLocalization.Away.lift s (g := ι)
    (IsLocalization.map_units Aₘ (⟨s, hs⟩ : 𝔪.primeCompl))
  have hf_comp : ∀ a : A, f (algebraMap A As a) = ι a :=
    fun a ↦ IsLocalization.Away.lift_eq s (IsLocalization.map_units Aₘ (⟨s, hs⟩ : 𝔪.primeCompl)) a
  obtain ⟨us, hus⟩ := IsLocalization.Away.algebraMap_isUnit (S := As) s
  have hlift_coeff : ∀ (i j : Fin m) (d : ℕ), ∃ c : As, f c = (M i j).coeff d := by
    intro i j d
    by_cases hd : d ∈ (M i j).support
    · have hmem : (i, j, d) ∈ S_idx := by
        simp only [S_idx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨i, j, d, hd, rfl⟩
      obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem
        (fun p : Fin m × Fin m × ℕ ↦ (u p.1 p.2.1 p.2.2).1) hmem
      refine ⟨(us⁻¹ : Asˣ) * algebraMap A As (e * r i j d), ?_⟩
      rw [map_mul, hf_comp, map_mul]
      have hfu : f (us⁻¹ : Asˣ) * ι s = 1 := by
        rw [← hf_comp, ← hus, ← map_mul, Units.inv_mul, map_one]
      calc f (us⁻¹ : Asˣ) * (ι e * ι (r i j d))
          = f (us⁻¹ : Asˣ) * (ι e * ((M i j).coeff d * ι (u i j d).1)) := by rw [← hu i j d]
        _ = (f (us⁻¹ : Asˣ) * (ι (u i j d).1 * ι e)) * (M i j).coeff d := by ring
        _ = (f (us⁻¹ : Asˣ) * ι s) * (M i j).coeff d := by rw [← map_mul, ← he]
        _ = (M i j).coeff d := by rw [hfu, one_mul]
    · refine ⟨0, ?_⟩
      have h0 : (M i j).coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
      rw [map_zero, h0]
  choose c hc using hlift_coeff
  let M' : Matrix (Fin m) (Fin m) (Polynomial As) := Matrix.of fun i j ↦
    ∑ d ∈ (M i j).support, Polynomial.monomial d (c i j d)
  refine ⟨s, hs, M', ?_⟩
  ext i j d
  change (Polynomial.map f (M' i j)).coeff d = (M i j).coeff d
  rw [Polynomial.coeff_map]
  simp only [M', Matrix.of_apply, Polynomial.finsetSum_coeff]
  by_cases hd : d ∈ (M i j).support
  · rw [Finset.sum_eq_single d]
    · rw [Polynomial.coeff_monomial_same]
      exact hc i j d
    · intro b _ hbd; simp [Polynomial.coeff_monomial, hbd]
    · intro h'; exact absurd hd h'
  · have h0 : (M i j).coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
    rw [Finset.sum_eq_zero]
    · rw [map_zero, h0]
    · intro b hb
      have hbd : b ≠ d := fun hEq ↦ hd (hEq ▸ hb)
      simp [Polynomial.coeff_monomial, hbd]

private theorem exists_away_kill_atPrime_matrix {A : Type u} [CommRing A]
    (𝔪 : Ideal A) [𝔪.IsPrime] {s : A} (hs : s ∉ 𝔪) {m : ℕ}
    (D : Matrix (Fin m) (Fin m) (Polynomial (Localization.Away s)))
    (hD : (Polynomial.mapRingHom (IsLocalization.Away.lift s
      (g := algebraMap A (Localization.AtPrime 𝔪))
      (IsLocalization.map_units (Localization.AtPrime 𝔪) (⟨s, hs⟩ : 𝔪.primeCompl)))).mapMatrix
      D = 0) :
    ∃ (u : A) (_ : u ∉ 𝔪),
      (Polynomial.mapRingHom (IsLocalization.Away.lift s
        (g := algebraMap A (Localization.Away (s * u)))
        (away_mul_isUnit_left s u))).mapMatrix D = 0 := by
  let As := Localization.Away s
  let Aₘ := Localization.AtPrime 𝔪
  let f : As →+* Aₘ := IsLocalization.Away.lift s (g := algebraMap A Aₘ)
    (IsLocalization.map_units Aₘ (⟨s, hs⟩ : 𝔪.primeCompl))
  have hf_comp : ∀ a : A, f (algebraMap A As a) = algebraMap A Aₘ a :=
    fun a ↦ IsLocalization.Away.lift_eq s (IsLocalization.map_units Aₘ (⟨s, hs⟩ : 𝔪.primeCompl)) a
  have hkill : ∀ (i j : Fin m) (d : ℕ), ∃ v : 𝔪.primeCompl,
      algebraMap A As v.1 * (D i j).coeff d = 0 := fun i j d ↦ by
    obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hda⟩ := IsLocalization.surj (Submonoid.powers s) ((D i j).coeff d)
    have hcoeff0 : f ((D i j).coeff d) = 0 := by
      have h := congrArg (fun p : Polynomial Aₘ ↦ p.coeff d) (congrFun (congrFun hD i) j)
      simpa [RingHom.mapMatrix_apply, Polynomial.coeff_map] using h
    have ha0 : algebraMap A Aₘ a = 0 := by
      have := congrArg f hda
      rw [map_mul, hcoeff0, zero_mul, hf_comp] at this
      exact this.symm
    obtain ⟨v, hva⟩ := (IsLocalization.map_eq_zero_iff 𝔪.primeCompl Aₘ a).mp ha0
    refine ⟨v, ?_⟩
    obtain ⟨us, hus⟩ := IsLocalization.Away.algebraMap_isUnit (S := As) s
    have hmul0 : algebraMap A As (s ^ k) * (algebraMap A As v.1 * (D i j).coeff d) = 0 := by
      calc algebraMap A As (s ^ k) * (algebraMap A As v.1 * (D i j).coeff d)
          = algebraMap A As v.1 * ((D i j).coeff d * algebraMap A As (s ^ k)) := by ring
        _ = algebraMap A As (v.1 * a) := by rw [hda, map_mul]
        _ = 0 := by rw [hva, map_zero]
    calc algebraMap A As v.1 * (D i j).coeff d
        = ((us⁻¹ : Asˣ) ^ k * (us : As) ^ k) * (algebraMap A As v.1 * (D i j).coeff d) := by
            rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
      _ = (us⁻¹ : Asˣ) ^ k *
            (algebraMap A As (s ^ k) * (algebraMap A As v.1 * (D i j).coeff d)) := by
              rw [map_pow, ← hus, mul_assoc]
      _ = 0 := by rw [hmul0, mul_zero]
  choose v hv using hkill
  let S_idx : Finset (Fin m × Fin m × ℕ) :=
    Finset.univ.biUnion fun i : Fin m ↦
      Finset.univ.biUnion fun j : Fin m ↦
        (D i j).support.image fun d ↦ (i, j, d)
  let u : A := ∏ p ∈ S_idx, (v p.1 p.2.1 p.2.2).1
  have hu : u ∉ 𝔪 := by
    change u ∈ 𝔪.primeCompl
    exact 𝔪.primeCompl.prod_mem fun p _ ↦ (v p.1 p.2.1 p.2.2).2
  refine ⟨u, hu, ?_⟩
  let Asu := Localization.Away (s * u)
  let g : As →+* Asu := IsLocalization.Away.lift s (g := algebraMap A Asu)
    (away_mul_isUnit_left s u)
  have hg_comp : ∀ a : A, g (algebraMap A As a) = algebraMap A Asu a :=
    fun a ↦ IsLocalization.Away.lift_eq s (away_mul_isUnit_left s u) a
  obtain ⟨uu, huu⟩ := away_mul_isUnit_right s u
  ext i j d
  change (Polynomial.map g (D i j)).coeff d = 0
  rw [Polynomial.coeff_map]
  by_cases hd : d ∈ (D i j).support
  · have hmem : (i, j, d) ∈ S_idx := by
      simp only [S_idx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨i, j, d, hd, rfl⟩
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem
      (fun p : Fin m × Fin m × ℕ ↦ (v p.1 p.2.1 p.2.2).1) hmem
    have hkill_u : algebraMap A As u * (D i j).coeff d = 0 := by
      have hu_eq : u = (v i j d).1 * e := he
      rw [hu_eq, map_mul, mul_comm (algebraMap A As (v i j d).1), mul_assoc, hv i j d, mul_zero]
    have hg0 : algebraMap A Asu u * g ((D i j).coeff d) = 0 := by
      rw [← hg_comp, ← map_mul, hkill_u, map_zero]
    calc g ((D i j).coeff d)
        = (uu⁻¹ : Asuˣ) * (uu * g ((D i j).coeff d)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (uu⁻¹ : Asuˣ) * (algebraMap A Asu u * g ((D i j).coeff d)) := by rw [huu]
      _ = 0 := by rw [hg0, mul_zero]
  · have h0 : (D i j).coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
    rw [h0, map_zero]

private theorem exists_away_conj_of_atPrime {A : Type u} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A)) (𝔪 : Ideal A) [𝔪.IsPrime]
    (h𝔪 : let ι := Polynomial.mapRingHom (algebraMap A (Localization.AtPrime 𝔪))
      ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.AtPrime 𝔪)),
        U.1 * ι.mapMatrix E * (U⁻¹).1 =
          (constAtZero (Localization.AtPrime 𝔪)).mapMatrix (ι.mapMatrix E)) :
    ∃ (t : A) (_ : t ∉ 𝔪),
      let ι := Polynomial.mapRingHom (algebraMap A (Localization.Away t))
      ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away t)),
        U.1 * ι.mapMatrix E * (U⁻¹).1 =
          (constAtZero (Localization.Away t)).mapMatrix (ι.mapMatrix E) := by
  obtain ⟨U, hU⟩ := h𝔪
  obtain ⟨s₁, hs₁, M₁, hM₁⟩ := clear_denom_atPrime_matrix 𝔪 U.1
  obtain ⟨s₂, hs₂, M₂, hM₂⟩ := clear_denom_atPrime_matrix 𝔪 (U⁻¹).1
  let s : A := s₁ * s₂
  have hs : s ∉ 𝔪 := 𝔪.primeCompl.mul_mem hs₁ hs₂
  let As := Localization.Away s
  let Aₘ := Localization.AtPrime 𝔪
  let g₁ : Localization.Away s₁ →+* As :=
    IsLocalization.Away.lift s₁ (g := algebraMap A As) (away_mul_isUnit_left s₁ s₂)
  let g₂ : Localization.Away s₂ →+* As :=
    IsLocalization.Away.lift s₂ (g := algebraMap A As) (away_mul_isUnit_right s₁ s₂)
  let f : As →+* Aₘ := IsLocalization.Away.lift s (g := algebraMap A Aₘ)
    (IsLocalization.map_units Aₘ (⟨s, hs⟩ : 𝔪.primeCompl))
  have hfg₁ : f.comp g₁ = IsLocalization.Away.lift s₁ (g := algebraMap A Aₘ)
      (IsLocalization.map_units Aₘ (⟨s₁, hs₁⟩ : 𝔪.primeCompl)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s₁)
    exact RingHom.ext fun a ↦ by simp [f, g₁]
  have hfg₂ : f.comp g₂ = IsLocalization.Away.lift s₂ (g := algebraMap A Aₘ)
      (IsLocalization.map_units Aₘ (⟨s₂, hs₂⟩ : 𝔪.primeCompl)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s₂)
    exact RingHom.ext fun a ↦ by simp [f, g₂]
  let N₁ := (Polynomial.mapRingHom g₁).mapMatrix M₁
  let N₂ := (Polynomial.mapRingHom g₂).mapMatrix M₂
  have hN₁ : (Polynomial.mapRingHom f).mapMatrix N₁ = U.1 := by
    rw [← mapMatrix_comp, Polynomial.mapRingHom_comp, hfg₁]; exact hM₁
  have hN₂ : (Polynomial.mapRingHom f).mapMatrix N₂ = (U⁻¹).1 := by
    rw [← mapMatrix_comp, Polynomial.mapRingHom_comp, hfg₂]; exact hM₂
  let Es := (Polynomial.mapRingHom (algebraMap A As)).mapMatrix E
  have hEs : (Polynomial.mapRingHom f).mapMatrix Es =
      (Polynomial.mapRingHom (algebraMap A Aₘ)).mapMatrix E := by
    rw [← mapMatrix_comp, Polynomial.mapRingHom_comp,
      away_lift_comp s (algebraMap A Aₘ) (IsLocalization.map_units Aₘ (⟨s, hs⟩ : 𝔪.primeCompl))]
  let D₁ := N₁ * N₂ - 1
  let D₂ := N₂ * N₁ - 1
  let D₃ := N₁ * Es * N₂ - (constAtZero As).mapMatrix Es
  have hD₁ : (Polynomial.mapRingHom f).mapMatrix D₁ = 0 := by
    rw [show D₁ = N₁ * N₂ - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      hN₁, hN₂, Units.mul_inv, sub_self]
  have hD₂ : (Polynomial.mapRingHom f).mapMatrix D₂ = 0 := by
    rw [show D₂ = N₂ * N₁ - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      hN₁, hN₂, Units.inv_mul, sub_self]
  have hD₃ : (Polynomial.mapRingHom f).mapMatrix D₃ = 0 := by
    rw [show D₃ = N₁ * Es * N₂ - (constAtZero As).mapMatrix Es from rfl, mapMatrix_sub,
      mapMatrix_mul, mapMatrix_mul, hN₁, hN₂, hEs, ← mapMatrix_comp,
      mapRingHom_comp_constAtZero, mapMatrix_comp, hEs]
    exact sub_eq_zero.mpr hU
  obtain ⟨u₁, hu₁, hkill₁⟩ := exists_away_kill_atPrime_matrix 𝔪 hs D₁ hD₁
  obtain ⟨u₂, hu₂, hkill₂⟩ := exists_away_kill_atPrime_matrix 𝔪 hs D₂ hD₂
  obtain ⟨u₃, hu₃, hkill₃⟩ := exists_away_kill_atPrime_matrix 𝔪 hs D₃ hD₃
  let u : A := u₁ * u₂ * u₃
  have hsu_not : s * u ∉ 𝔪 :=
    𝔪.primeCompl.mul_mem hs (𝔪.primeCompl.mul_mem (𝔪.primeCompl.mul_mem hu₁ hu₂) hu₃)
  let Asu := Localization.Away (s * u)
  let htot : As →+* Asu := IsLocalization.Away.lift s (g := algebraMap A Asu)
    (away_mul_isUnit_left s u)
  have hkill_tot : ∀ (v w : A) (D : Matrix (Fin m) (Fin m) (Polynomial As)),
      s * u = (s * v) * w →
      (Polynomial.mapRingHom (IsLocalization.Away.lift s
        (g := algebraMap A (Localization.Away (s * v)))
        (away_mul_isUnit_left s v))).mapMatrix D = 0 →
      (Polynomial.mapRingHom htot).mapMatrix D = 0 := by
    intro v w D hfac_u hDv
    have hsv : IsUnit (algebraMap A Asu (s * v)) := by
      have hall := IsLocalization.Away.algebraMap_isUnit (S := Asu) (s * u)
      have hm : algebraMap A Asu (s * u) = algebraMap A Asu (s * v) * algebraMap A Asu w := by
        rw [← map_mul]; exact congrArg (algebraMap A Asu) hfac_u
      rw [hm] at hall
      exact isUnit_of_mul_isUnit_left hall
    let qv : Localization.Away (s * v) →+* Asu :=
      IsLocalization.Away.lift (s * v) (g := algebraMap A Asu) hsv
    have hfac : qv.comp (IsLocalization.Away.lift s
        (g := algebraMap A (Localization.Away (s * v))) (away_mul_isUnit_left s v)) = htot := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      exact RingHom.ext fun a ↦ by simp [qv, htot]
    rw [← hfac, ← Polynomial.mapRingHom_comp, mapMatrix_comp, hDv, map_zero]
  have h1 := hkill_tot u₁ (u₂ * u₃) D₁ (by simp only [u]; ring) hkill₁
  have h2 := hkill_tot u₂ (u₁ * u₃) D₂ (by simp only [u]; ring) hkill₂
  have h3 := hkill_tot u₃ (u₁ * u₂) D₃ (by simp only [u]; ring) hkill₃
  refine ⟨s * u, hsu_not, ⟨(Polynomial.mapRingHom htot).mapMatrix N₁,
    (Polynomial.mapRingHom htot).mapMatrix N₂, ?_, ?_⟩, ?_⟩
  · rw [show D₁ = N₁ * N₂ - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      sub_eq_zero] at h1
    exact h1
  · rw [show D₂ = N₂ * N₁ - 1 from rfl, mapMatrix_sub, mapMatrix_mul, mapMatrix_one,
      sub_eq_zero] at h2
    exact h2
  · have hEsu : (Polynomial.mapRingHom htot).mapMatrix Es =
        (Polynomial.mapRingHom (algebraMap A Asu)).mapMatrix E := by
      rw [← mapMatrix_comp, Polynomial.mapRingHom_comp,
        away_lift_comp s (algebraMap A Asu) (away_mul_isUnit_left s u)]
    change (Polynomial.mapRingHom htot).mapMatrix N₁ *
        (Polynomial.mapRingHom (algebraMap A Asu)).mapMatrix E *
        (Polynomial.mapRingHom htot).mapMatrix N₂ =
      (constAtZero Asu).mapMatrix ((Polynomial.mapRingHom (algebraMap A Asu)).mapMatrix E)
    rw [show D₃ = N₁ * Es * N₂ - (constAtZero As).mapMatrix Es from rfl, mapMatrix_sub,
      mapMatrix_mul, mapMatrix_mul, hEsu,
      ← mapMatrix_comp (Polynomial.mapRingHom htot) (constAtZero As),
      mapRingHom_comp_constAtZero, mapMatrix_comp, hEsu, sub_eq_zero] at h3
    exact h3

end LocalPatchingHelpers

/-- **Matrix Quillen Patching Theorem**: if `E ∈ M_m(A[X])` is locally (at every maximal ideal `𝔪`
of `A`) conjugate in `GL_m(A_𝔪[X])` to the constant matrix `C (E_𝔪(0))`, then `E` is globally
conjugate in `GL_m(A[X])` to `C (E(0))`. -/
theorem exists_gl_conj_eq_const_of_local {A : Type u} [CommRing A] {m : ℕ}
    (E : Matrix (Fin m) (Fin m) (Polynomial A))
    (hlocal : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal],
      let ι := Polynomial.mapRingHom (algebraMap A (Localization.AtPrime 𝔪))
      ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.AtPrime 𝔪)),
        U.1 * ι.mapMatrix E * (U⁻¹).1 =
          (constAtZero (Localization.AtPrime 𝔪)).mapMatrix (ι.mapMatrix E)) :
    ∃ U : GeneralLinearGroup (Fin m) (Polynomial A),
      U.1 * E * (U⁻¹).1 = (constAtZero A).mapMatrix E := by
  let I : Ideal A :=
    { carrier := {s : A |
        let ι := Polynomial.mapRingHom (algebraMap A (Localization.Away s))
        ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away s)),
          U.1 * ι.mapMatrix E * (U⁻¹).1 =
            (constAtZero (Localization.Away s)).mapMatrix (ι.mapMatrix E)}
      zero_mem' := by
        change ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away (0 : A))), _
        have h01 : (0 : Localization.Away (0 : A)) = 1 := by
          obtain ⟨u, hu⟩ :=
            IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0 : A)) (0 : A)
          rw [map_zero] at hu
          have h := Units.mul_inv u; rw [hu, zero_mul] at h; exact h
        have _ : Subsingleton (Localization.Away (0 : A)) := subsingleton_of_zero_eq_one h01
        exact ⟨1, Subsingleton.elim _ _⟩
      smul_mem' := fun a s hs ↦ by
        change ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away (a * s))), _
        obtain ⟨U, hU⟩ := hs
        let f : Localization.Away s →+* Localization.Away (a * s) :=
          IsLocalization.Away.lift s (g := algebraMap A (Localization.Away (a * s)))
            (away_mul_isUnit_right a s)
        have h := conj_constAtZero_map f
          ((Polynomial.mapRingHom (algebraMap A (Localization.Away s))).mapMatrix E) U hU
        rw [← mapMatrix_comp, Polynomial.mapRingHom_comp,
          away_lift_comp s (algebraMap A (Localization.Away (a * s)))
            (away_mul_isUnit_right a s)] at h
        exact ⟨GeneralLinearGroup.map (Polynomial.mapRingHom f) U, h⟩
      add_mem' := fun {s₁ s₂} hs₁ hs₂ ↦ by
        change ∃ U : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away (s₁ + s₂))), _
        let A' := Localization.Away (s₁ + s₂)
        let t₁ : A' := algebraMap A A' s₁
        let t₂ : A' := algebraMap A A' s₂
        have hu : IsUnit (t₁ + t₂) := by
          rw [← map_add]; exact IsLocalization.Away.algebraMap_isUnit (s₁ + s₂)
        let E' := (Polynomial.mapRingHom (algebraMap A A')).mapMatrix E
        obtain ⟨U₁, hU₁⟩ := hs₁
        obtain ⟨U₂, hU₂⟩ := hs₂
        have htr : ∀ (s : A) (U : GeneralLinearGroup (Fin m) (Polynomial (Localization.Away s))),
            U.1 * (Polynomial.mapRingHom (algebraMap A (Localization.Away s))).mapMatrix E *
              (U⁻¹).1 = (constAtZero (Localization.Away s)).mapMatrix
                ((Polynomial.mapRingHom (algebraMap A (Localization.Away s))).mapMatrix E) →
            let t : A' := algebraMap A A' s
            let ft : Localization.Away s →+* Localization.Away t :=
              IsLocalization.Away.lift s
                (g := (algebraMap A' (Localization.Away t)).comp (algebraMap A A'))
                (IsLocalization.Away.algebraMap_isUnit t)
            (GeneralLinearGroup.map (Polynomial.mapRingHom ft) U).1 *
              (Polynomial.mapRingHom (algebraMap A' (Localization.Away t))).mapMatrix E' *
              ((GeneralLinearGroup.map (Polynomial.mapRingHom ft) U)⁻¹).1 =
              (constAtZero (Localization.Away t)).mapMatrix
                ((Polynomial.mapRingHom (algebraMap A' (Localization.Away t))).mapMatrix E') := by
          intro s U hU t ft
          have h := conj_constAtZero_map ft
            ((Polynomial.mapRingHom (algebraMap A (Localization.Away s))).mapMatrix E) U hU
          rwa [← mapMatrix_comp, Polynomial.mapRingHom_comp,
            away_lift_comp s _ (IsLocalization.Away.algebraMap_isUnit t),
            ← Polynomial.mapRingHom_comp, mapMatrix_comp] at h
        exact patch_two_away E' hu _ (htr s₁ U₁ hU₁) _ (htr s₂ U₂ hU₂) }
  have hItop : I = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨t, ht, hUt⟩ := exists_away_conj_of_atPrime E 𝔪 (hlocal 𝔪)
    exact ht (hle hUt)
  have h1I : (1 : A) ∈ I := by rw [hItop]; trivial
  obtain ⟨U₁, hU₁⟩ := h1I
  let f : Localization.Away (1 : A) →+* A :=
    IsLocalization.Away.lift (1 : A) (g := RingHom.id A) isUnit_one
  have h := conj_constAtZero_map f
    ((Polynomial.mapRingHom (algebraMap A (Localization.Away (1 : A)))).mapMatrix E) U₁ hU₁
  rw [← mapMatrix_comp, Polynomial.mapRingHom_comp,
    away_lift_comp (1 : A) (RingHom.id A) isUnit_one, Polynomial.mapRingHom_id, mapMatrix_id] at h
  exact ⟨GeneralLinearGroup.map (Polynomial.mapRingHom f) U₁, h⟩

/-- Concrete example over `Polynomial ℤ`: the non-constant idempotent `2 × 2` matrix `E` with
entries `(1, X; 0, 0)` differs from its constant evaluation `(constAtZero ℤ).mapMatrix E`, is
globally conjugated to `(constAtZero ℤ).mapMatrix E` by the elementary transvection `U` with
entries `(1, X; 0, 1)` in `GL_2(ℤ[X])`, and satisfies the local conjugation hypothesis of
`Matrix.exists_gl_conj_eq_const_of_local` at every maximal ideal `𝔪` of `ℤ`. -/
theorem exists_nonconstant_gl_conj_constAtZero_int :
    ∃ (E : Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
      (U : GeneralLinearGroup (Fin 2) (Polynomial ℤ)),
      E * E = E ∧
      E ≠ (constAtZero ℤ).mapMatrix E ∧
      U.1 * E * (U⁻¹).1 = (constAtZero ℤ).mapMatrix E ∧
      (∀ (𝔪 : Ideal ℤ) [𝔪.IsMaximal],
        let ι := Polynomial.mapRingHom (algebraMap ℤ (Localization.AtPrime 𝔪))
        ∃ V : GeneralLinearGroup (Fin 2) (Polynomial (Localization.AtPrime 𝔪)),
          V.1 * ι.mapMatrix E * (V⁻¹).1 =
            (constAtZero (Localization.AtPrime 𝔪)).mapMatrix (ι.mapMatrix E)) := by
  let E : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => Polynomial.X
    | 1, 0 => 0
    | 1, 1 => 0
  let M : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => Polynomial.X
    | 1, 0 => 0
    | 1, 1 => 1
  let Minv : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => -Polynomial.X
    | 1, 0 => 0
    | 1, 1 => 1
  have hMMinv : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  have hMinvM : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
  let U : GeneralLinearGroup (Fin 2) (Polynomial ℤ) := ⟨M, Minv, hMMinv, hMinvM⟩
  have hE_idem : E * E = E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_two]
  have hE_ne : E ≠ (constAtZero ℤ).mapMatrix E := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    exact constAtZero_X_ne_X_int h01.symm
  have hU_conj : U.1 * E * (U⁻¹).1 = (constAtZero ℤ).mapMatrix E := by
    change M * E * Minv = (constAtZero ℤ).mapMatrix E
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, E, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨E, U, hE_idem, hE_ne, hU_conj, fun 𝔪 _ ↦ ?_⟩
  exact ⟨GeneralLinearGroup.map (Polynomial.mapRingHom (algebraMap ℤ (Localization.AtPrime 𝔪))) U,
    conj_constAtZero_map (algebraMap ℤ (Localization.AtPrime 𝔪)) E U hU_conj⟩

end Matrix

end
