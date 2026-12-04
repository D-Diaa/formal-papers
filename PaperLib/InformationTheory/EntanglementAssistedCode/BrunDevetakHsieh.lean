module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.EntanglementAssistedCode.HermitianStabilizer
import Mathlib.Tactic.LinearCombination

/-!
# The Brun–Devetak–Hsieh Theorem and MDS Entanglement-Assisted Quantum Codes

This module establishes the characteristic-free Hermitian Brun–Devetak–Hsieh (BDH) theorem
constructing `[[n, 2 * k + c - n, d; c]]_q` Entanglement-Assisted Quantum Error-Correcting Codes
over any `q`-ary alphabet `Q` from classical `[n, k, d]_{q^2}` linear codes with parity-check
Hermitian Gram rank `c = rank(H * (H.map σ)ᵀ) = n - k - dim(Hull_σ(C))`, its MDS specialization and
Hermitian-dual `[n, k, n - k + 1]_{q^2}`-to-`[[n, n - k - ℓ, k + 1; k - ℓ]]_q` MDS EAQECC
reduction, extremal ebit-count characterizations (`c = 0` stabilizer regime and `c = k` Hermitian
LCD regime), and the universal `[[2, 1, 2; 1]]_q` entangled Bell code for every `q ≥ 2`.

## Main declarations

* `EntanglementAssisted.eaAlphabetEquiv`, `EntanglementAssisted.isEAQECC_map_eaAlphabetEquiv`, and
  `EntanglementAssisted.isMDSEAQECC_map_eaAlphabetEquiv`: unitary alphabet transport preserving
  EAQECC and MDS EAQECC parameters.
* `EntanglementAssisted.exists_ebit_isotropic_extension`: characteristic-free isotropic `c`-ebit
  extension of a classical code `C ≤ ι → E`
  (`c = |ι| - dim C - dim (PaperLib.LinearCode.galoisHull σ C)`).
* `EntanglementAssisted.brun_devetak_hsieh_eaqecc` and
  `EntanglementAssisted.brun_devetak_hsieh_mds_eaqecc`: general and MDS Hermitian BDH theorems.
* `EntanglementAssisted.exists_mds_eaqecc_of_hermitian_mds`: `[[n, n - k - ℓ, k + 1; k - ℓ]]_q`
  MDS EAQECC construction from `[n, k, n - k + 1]_{q^2}` MDS codes with `ℓ`-dimensional `σ`-hull.
* `EntanglementAssisted.ebit_count_eq_zero_iff_isGaloisSelfOrthogonal` and
  `EntanglementAssisted.ebit_count_eq_finrank_iff_isGaloisLCD`: extremal `c = 0` and `c = k`
  characterizations.
* `EntanglementAssisted.exists_mds_eaqecc_two_one_two_one`: universal `[[2, 1, 2; 1]]_q` MDS
  EAQECC for every finite alphabet `Q` with `|Q| ≥ 2`.
-/

public section

noncomputable section

namespace EntanglementAssisted

open scoped ComplexOrder Matrix

/-! ### 1. Nontriviality and Unitary Alphabet Transport on `EAQuditSpace` -/

section AlphabetTransport

/-- Unitary `ℂ`-linear equivalence `EAQuditSpace Q₁ ι c ≃ₗ[ℂ] EAQuditSpace Q₂ ι c` induced by a
bijection `e : Q₁ ≃ Q₂` of qudit alphabets. -/
def eaAlphabetEquiv {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (ι : Type*) (c : ℕ) :
    EAQuditSpace Q₁ ι c ≃ₗ[ℂ] EAQuditSpace Q₂ ι c where
  toFun v := WithLp.toLp 2 (fun x ↦ v.ofLp (e.symm ∘ x))
  invFun w := WithLp.toLp 2 (fun y ↦ w.ofLp (e ∘ y))
  map_add' _ _ := by apply PiLp.ext; intro _; rfl
  map_smul' _ _ := by apply PiLp.ext; intro _; rfl
  left_inv v := by
    apply PiLp.ext; intro y
    change v.ofLp ((e.symm ∘ e) ∘ y) = v.ofLp y
    simp
  right_inv w := by
    apply PiLp.ext; intro x
    change w.ofLp ((e ∘ e.symm) ∘ x) = w.ofLp x
    simp

/-- Coordinate action of `eaAlphabetEquiv`. -/
@[simp]
theorem eaAlphabetEquiv_ofLp_apply {Q₁ Q₂ : Type*} (e : Q₁ ≃ Q₂) (ι : Type*) (c : ℕ)
    (v : EAQuditSpace Q₁ ι c) (x : (ι ⊕ Fin c) → Q₂) :
    (eaAlphabetEquiv e ι c v).ofLp x = v.ofLp (e.symm ∘ x) := by rfl

/-- `eaAlphabetEquiv` preserves complex inner products. -/
theorem inner_eaAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype ι]
    [DecidableEq ι] {c : ℕ} (e : Q₁ ≃ Q₂) (u v : EAQuditSpace Q₁ ι c) :
    inner ℂ (eaAlphabetEquiv e ι c u) (eaAlphabetEquiv e ι c v) = inner ℂ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let πe : ((ι ⊕ Fin c) → Q₂) ≃ ((ι ⊕ Fin c) → Q₁) := Equiv.piCongrRight fun _ ↦ e.symm
  exact Equiv.sum_comp πe fun y ↦ inner ℂ (u.ofLp y) (v.ofLp y)

/-- Conjugating an operator supported on register subset `T` by `eaAlphabetEquiv` preserves
`IsRegisterSupportedOn T`. -/
theorem isRegisterSupportedOn_conj_eaAlphabetEquiv {Q₁ Q₂ ι : Type*} (e : Q₁ ≃ Q₂) {c : ℕ}
    {T : Finset (ι ⊕ Fin c)} {E₂ : EAQuditSpace Q₂ ι c →ₗ[ℂ] EAQuditSpace Q₂ ι c}
    (hE₂ : IsRegisterSupportedOn T E₂) :
    IsRegisterSupportedOn T
      ((eaAlphabetEquiv e ι c).symm.toLinearMap.comp
        (E₂.comp (eaAlphabetEquiv e ι c).toLinearMap)) := by
  let _ : DecidableEq Q₁ := Classical.typeDecidableEq Q₁
  let _ : DecidableEq Q₂ := Classical.typeDecidableEq Q₂
  let _ : DecidableEq ((ι ⊕ Fin c) → Q₁) := Classical.typeDecidableEq _
  let _ : DecidableEq ((ι ⊕ Fin c) → Q₂) := Classical.typeDecidableEq _
  rw [isRegisterSupportedOn_def] at hE₂ ⊢
  obtain ⟨M₂, hM₂⟩ := hE₂
  refine ⟨Matrix.of fun xloc yloc ↦ M₂ (e ∘ xloc) (e ∘ yloc), fun x y ↦ ?_⟩
  rw [eaOpMat_apply]
  change (E₂ (eaAlphabetEquiv e ι c (EuclideanSpace.single y 1))).ofLp (e ∘ x) = _
  have hsingle : eaAlphabetEquiv e ι c (EuclideanSpace.single y 1) =
      EuclideanSpace.single (e ∘ y) 1 := by
    apply PiLp.ext; intro z
    rw [eaAlphabetEquiv_ofLp_apply]
    simp only [PiLp.ofLp_single, Pi.single_apply]
    have heq : (e.symm ∘ z = y) ↔ (z = e ∘ y) := by
      constructor
      · intro h; ext j; exact (e.eq_symm_apply.mp (congrFun h j).symm).symm
      · intro h; ext j; simp [h]
    by_cases hz : z = e ∘ y
    · rw [ite_eq_left (heq.mpr hz), ite_eq_left hz]
    · rw [ite_eq_right (mt heq.mp hz), ite_eq_right hz]
  rw [hsingle, ← eaOpMat_apply E₂ (e ∘ x) (e ∘ y), hM₂ (e ∘ x) (e ∘ y)]
  by_cases hxy : ∀ j, j ∉ T → x j = y j
  · have hxy' : ∀ j, j ∉ T → (e ∘ x) j = (e ∘ y) j := fun j hj ↦ congrArg e (hxy j hj)
    rw [ite_eq_left hxy', ite_eq_left hxy, Matrix.of_apply]
    rfl
  · have hxy' : ¬ ∀ j, j ∉ T → (e ∘ x) j = (e ∘ y) j :=
      fun hc ↦ hxy fun j hj ↦ e.injective (hc j hj)
    rw [ite_eq_right hxy', ite_eq_right hxy]

/-- Conjugating a channel-supported operator on `S` by `eaAlphabetEquiv` preserves
`IsChannelSupportedOn S`. -/
theorem isChannelSupportedOn_conj_eaAlphabetEquiv {Q₁ Q₂ ι : Type*} (e : Q₁ ≃ Q₂) {c : ℕ}
    {S : Finset ι} {E₂ : EAQuditSpace Q₂ ι c →ₗ[ℂ] EAQuditSpace Q₂ ι c}
    (hE₂ : IsChannelSupportedOn S E₂) :
    IsChannelSupportedOn S
      ((eaAlphabetEquiv e ι c).symm.toLinearMap.comp
        (E₂.comp (eaAlphabetEquiv e ι c).toLinearMap)) :=
  (isChannelSupportedOn_def S _).mpr
    (isRegisterSupportedOn_conj_eaAlphabetEquiv e ((isChannelSupportedOn_def S E₂).mp hE₂))

/-- `DetectsChannelErrors t` is preserved under `Submodule.map (eaAlphabetEquiv e ι c)`. -/
theorem detectsChannelErrors_map_eaAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype ι] [DecidableEq ι] {c t : ℕ} (e : Q₁ ≃ Q₂)
    {C : Submodule ℂ (EAQuditSpace Q₁ ι c)} (hdet : DetectsChannelErrors t C) :
    DetectsChannelErrors t (C.map (eaAlphabetEquiv e ι c).toLinearMap) := by
  rw [detectsChannelErrors_def] at hdet ⊢
  intro S hS E₂ hE₂
  let Φ := eaAlphabetEquiv e ι c
  let E₁ := Φ.symm.toLinearMap.comp (E₂.comp Φ.toLinearMap)
  obtain ⟨μ, hμ⟩ := hdet S hS E₁ (isChannelSupportedOn_conj_eaAlphabetEquiv e hE₂)
  refine ⟨μ, fun u' hu' v' hv' ↦ ?_⟩
  rcases Submodule.mem_map.mp hu' with ⟨u, hu, rfl⟩
  rcases Submodule.mem_map.mp hv' with ⟨v, hv, rfl⟩
  change inner ℂ (Φ u) (E₂ (Φ v)) = μ * inner ℂ (Φ u) (Φ v)
  have h1 : inner ℂ (Φ u) (E₂ (Φ v)) = inner ℂ u (E₁ v) := by
    change inner ℂ (Φ u) (E₂ (Φ v)) = inner ℂ u (Φ.symm (E₂ (Φ v)))
    rw [← inner_eaAlphabetEquiv e u (Φ.symm (E₂ (Φ v))), Φ.apply_symm_apply]
  rw [h1, hμ u hu v hv, inner_eaAlphabetEquiv e u v]

/-- `IsEAQECC n k d c` is preserved under `Submodule.map (eaAlphabetEquiv e ι c)`. -/
theorem isEAQECC_map_eaAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype ι] [DecidableEq ι] {n k d c : ℕ} (e : Q₁ ≃ Q₂)
    {C : Submodule ℂ (EAQuditSpace Q₁ ι c)} (hC : IsEAQECC n k d c C) :
    IsEAQECC n k d c (C.map (eaAlphabetEquiv e ι c).toLinearMap) := by
  obtain ⟨hq, hn, hd, hdim, hdet⟩ := (isEAQECC_def n k d c C).mp hC
  rw [isEAQECC_def]
  have hcard : Fintype.card Q₂ = Fintype.card Q₁ := Fintype.card_congr e.symm
  refine ⟨hcard ▸ hq, hn, hd, ?_, detectsChannelErrors_map_eaAlphabetEquiv e hdet⟩
  rw [LinearEquiv.finrank_map_eq, hdim, hcard]

/-- `IsMDSEAQECC n k d c` is preserved under `Submodule.map (eaAlphabetEquiv e ι c)`. -/
theorem isMDSEAQECC_map_eaAlphabetEquiv {Q₁ Q₂ ι : Type*} [Fintype Q₁] [Fintype Q₂]
    [Fintype ι] [DecidableEq ι] {n k d c : ℕ} (e : Q₁ ≃ Q₂)
    {C : Submodule ℂ (EAQuditSpace Q₁ ι c)} (hC : IsMDSEAQECC n k d c C) :
    IsMDSEAQECC n k d c (C.map (eaAlphabetEquiv e ι c).toLinearMap) := by
  obtain ⟨hea, hdn, hsing⟩ := (isMDSEAQECC_def n k d c C).mp hC
  exact (isMDSEAQECC_def n k d c _).mpr ⟨isEAQECC_map_eaAlphabetEquiv e hea, hdn, hsing⟩

end AlphabetTransport

/-! ### 2. Characteristic-Free Anti-Orthonormal Bases and Isotropic Ebit Extension -/

section IsotropicExtension

variable {E ι : Type*} [Field E] [Fintype ι]

private def hermForm (σ : E ≃+* E) (x y : ι → E) : E :=
  ∑ i : ι, x i * σ (y i)

private lemma hermForm_add_left (σ : E ≃+* E) (x₁ x₂ y : ι → E) :
    hermForm σ (x₁ + x₂) y = hermForm σ x₁ y + hermForm σ x₂ y := by
  simp only [hermForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma hermForm_sub_left (σ : E ≃+* E) (x₁ x₂ y : ι → E) :
    hermForm σ (x₁ - x₂) y = hermForm σ x₁ y - hermForm σ x₂ y := by
  simp only [hermForm, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma hermForm_smul_left (σ : E ≃+* E) (a : E) (x y : ι → E) :
    hermForm σ (a • x) y = a * hermForm σ x y := by
  simp only [hermForm, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma hermForm_sum_left {κ : Type*} (s : Finset κ) (σ : E ≃+* E) (f : κ → ι → E)
    (y : ι → E) :
    hermForm σ (∑ r ∈ s, f r) y = ∑ r ∈ s, hermForm σ (f r) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermForm_add_left, ih]

private lemma hermForm_add_right (σ : E ≃+* E) (x y₁ y₂ : ι → E) :
    hermForm σ x (y₁ + y₂) = hermForm σ x y₁ + hermForm σ x y₂ := by
  simp only [hermForm, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

private lemma hermForm_smul_right (σ : E ≃+* E) (a : E) (x y : ι → E) :
    hermForm σ x (a • y) = σ a * hermForm σ x y := by
  simp only [hermForm, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermForm_swap {σ : E ≃+* E} (hσ : Function.Involutive σ) (x y : ι → E) :
    σ (hermForm σ x y) = hermForm σ y x := by
  simp only [hermForm, map_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hσ (y i), mul_comm]

private lemma exists_hermForm_eq_neg_one [Finite E] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    {W : Submodule E (ι → E)} (hW_pos : 0 < Module.finrank E W)
    (hnd : ∀ w ∈ W, (∀ z ∈ W, hermForm σ z w = 0) → w = 0) :
    ∃ v ∈ W, hermForm σ v v = -1 := by
  have hσ_coe (x : E) : (σ : E →+* E) x = σ x := rfl
  have hW_ne : W ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hW_pos; exact Nat.lt_irrefl 0 hW_pos
  have hex_aniso : ∃ u ∈ W, hermForm σ u u ≠ 0 := by
    by_contra h_iso
    push Not at h_iso
    obtain ⟨x, hxW, hx_ne⟩ := W.exists_mem_ne_zero_of_ne_bot hW_ne
    have hnot_all : ¬ ∀ z ∈ W, hermForm σ z x = 0 := fun hall ↦ hx_ne (hnd x hxW hall)
    push Not at hnot_all
    obtain ⟨z', hz'W, hz'_ne⟩ := hnot_all
    obtain ⟨y, hyW, hyx⟩ : ∃ y ∈ W, hermForm σ y x = 1 :=
      ⟨(hermForm σ z' x)⁻¹ • z', W.smul_mem _ hz'W,
        by rw [hermForm_smul_left, inv_mul_cancel₀ hz'_ne]⟩
    have hxy : hermForm σ x y = 1 := by rw [← hermForm_swap hσ.involutive y x, hyx, map_one]
    obtain ⟨a, ha⟩ :=
      FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := (σ : E →+* E)) 1
    have htr : a + σ a = 1 := by
      simpa only [RingHom.coe_relTrace_apply, OneMemClass.coe_one, hσ_coe] using
        congrArg (Subtype.val : (σ : E →+* E).eqLocusField (RingHom.id E) → E) ha
    have hzero := h_iso (x + a • y) (W.add_mem hxW (W.smul_mem a hyW))
    rw [hermForm_add_left, hermForm_add_right, hermForm_add_right,
      hermForm_smul_left σ a y x, hermForm_smul_right σ a x y,
      hermForm_smul_left σ a y (a • y), hermForm_smul_right σ a y y,
      h_iso x hxW, h_iso y hyW, hxy, hyx] at hzero
    exact one_ne_zero (by linear_combination -htr + hzero)
  obtain ⟨u, huW, hu_ne⟩ := hex_aniso
  let K₀ := (σ : E →+* E).eqLocusField (RingHom.id E)
  have hu_fix : hermForm σ u u ∈ K₀ := hermForm_swap hσ.involutive u u
  let s₀ : K₀ := ⟨hermForm σ u u, hu_fix⟩
  obtain ⟨t, ht⟩ :=
    FiniteField.IsQuadraticInvolution.relNorm_surjective (σ := (σ : E →+* E)) (-s₀⁻¹)
  have hnorm : t * σ t = -(hermForm σ u u)⁻¹ := by
    simpa only [RingHom.coe_relNorm_apply, Subfield.coe_neg, Subfield.coe_inv, hσ_coe, s₀]
      using congrArg (Subtype.val : K₀ → E) ht
  refine ⟨t • u, W.smul_mem t huW, ?_⟩
  rw [hermForm_smul_left, hermForm_smul_right]
  calc t * (σ t * hermForm σ u u) = (t * σ t) * hermForm σ u u := by ring
    _ = -(hermForm σ u u)⁻¹ * hermForm σ u u := by rw [hnorm]
    _ = -((hermForm σ u u)⁻¹ * hermForm σ u u) := by ring
    _ = -1 := by rw [inv_mul_cancel₀ hu_ne]

private lemma exists_antiOrthonormal_family [Finite E] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)] :
    ∀ (m : ℕ) (W : Submodule E (ι → E)),
      Module.finrank E W = m →
      (∀ w ∈ W, (∀ z ∈ W, hermForm σ z w = 0) → w = 0) →
      ∃ e : Fin m → (ι → E),
        (∀ r, e r ∈ W) ∧
        ∀ r s, hermForm σ (e r) (e s) = if r = s then -1 else 0
  | 0, _, _, _ => ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | m + 1, W, hdim, hnd => by
    obtain ⟨v₀, hv₀W, hv₀_sq⟩ :=
      exists_hermForm_eq_neg_one σ (by omega : 0 < Module.finrank E W) hnd
    let φ : W →ₗ[E] E :=
      { toFun := fun w ↦ hermForm σ w.1 v₀
        map_add' := fun x y ↦ hermForm_add_left σ x.1 y.1 v₀
        map_smul' := fun c x ↦ by
          simpa only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul] using
            hermForm_smul_left σ c x.1 v₀ }
    have hφ_surj : Function.Surjective φ := fun c ↦
      ⟨(-c) • ⟨v₀, hv₀W⟩, by
        change hermForm σ ((-c) • v₀) v₀ = c
        rw [hermForm_smul_left, hv₀_sq]; ring⟩
    have hker_dim : Module.finrank E (LinearMap.ker φ) = m := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, hdim] at h1
      omega
    let W' : Submodule E (ι → E) := (LinearMap.ker φ).map W.subtype
    have hW'_le : W' ≤ W := Submodule.map_subtype_le W (LinearMap.ker φ)
    have hW'_mem (x : ι → E) : x ∈ W' ↔ x ∈ W ∧ hermForm σ x v₀ = 0 := by
      constructor
      · rintro ⟨⟨y, hyW⟩, hy_ker, rfl⟩; exact ⟨hyW, hy_ker⟩
      · rintro ⟨hxW, hx0⟩; exact ⟨⟨x, hxW⟩, hx0, rfl⟩
    have hW'_dim : Module.finrank E W' = m :=
      (Submodule.finrank_map_subtype_eq W (LinearMap.ker φ)).trans hker_dim
    have hW'_nd : ∀ w ∈ W', (∀ z ∈ W', hermForm σ z w = 0) → w = 0 := by
      intro w hw hall
      obtain ⟨hwW, hw0⟩ := (hW'_mem w).mp hw
      have hv₀w : hermForm σ v₀ w = 0 := by
        rw [← hermForm_swap hσ.involutive w v₀, hw0, map_zero]
      refine hnd w hwW fun x hxW ↦ ?_
      have hx' : x + hermForm σ x v₀ • v₀ ∈ W' := by
        rw [hW'_mem]
        refine ⟨W.add_mem hxW (W.smul_mem _ hv₀W), ?_⟩
        rw [hermForm_add_left, hermForm_smul_left, hv₀_sq]; ring
      have h0 := hall _ hx'
      rw [hermForm_add_left, hermForm_smul_left, hv₀w, mul_zero, add_zero] at h0
      exact h0
    obtain ⟨e', he'W', he'_orth⟩ := exists_antiOrthonormal_family σ m W' hW'_dim hW'_nd
    refine ⟨Fin.cons v₀ e', fun r ↦ Fin.cases hv₀W (fun i ↦ hW'_le (he'W' i)) r, fun r s ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) r
    · refine Fin.cases ?_ (fun j ↦ ?_) s
      · simp [hv₀_sq]
      · have hj0 := ((hW'_mem (e' j)).mp (he'W' j)).2
        have h0j : hermForm σ v₀ (e' j) = 0 := by
          rw [← hermForm_swap hσ.involutive (e' j) v₀, hj0, map_zero]
        have hne : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right hne, h0j]
    · refine Fin.cases ?_ (fun j ↦ ?_) s
      · have hi0 := ((hW'_mem (e' i)).mp (he'W' i)).2
        simp only [Fin.cons_succ, Fin.cons_zero,
          ite_eq_right (Fin.succ_ne_zero i), hi0]
      · simp only [Fin.cons_succ, Fin.succ_inj, he'_orth i j]

/-- **Characteristic-free isotropic `c`-ebit extension of the Hermitian dual**: for any classical
linear code `C : TauCeti.LinearCode E ι` over a finite field `E` with quadratic involution `σ`, let
`c = Fintype.card ι - Module.finrank E C - Module.finrank E (PaperLib.LinearCode.galoisHull σ C)`.
There exists an extended `σ`-Hermitian self-orthogonal code `D_ext` on `ι ⊕ Fin c` of dimension
`Fintype.card ι - Module.finrank E C` whose `σ`-Galois dual meets the channel slice `Sum.elim x 0`
precisely in `C` (`Sum.elim x 0 ∈ σ.galoisDual D_ext ↔ x ∈ C`). -/
theorem exists_ebit_isotropic_extension [Finite E] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (C : TauCeti.LinearCode E ι) :
    let c := Fintype.card ι - Module.finrank E C -
      Module.finrank E (PaperLib.LinearCode.galoisHull σ C)
    ∃ D_ext : TauCeti.LinearCode E (ι ⊕ Fin c),
      Module.finrank E D_ext = Fintype.card ι - Module.finrank E C ∧
      PaperLib.LinearCode.IsGaloisSelfOrthogonal σ D_ext ∧
      ∀ x : ι → E, Sum.elim x 0 ∈ σ.galoisDual D_ext ↔ x ∈ C := by
  intro c
  let D : Submodule E (ι → E) := σ.galoisDual C
  let H : Submodule E (ι → E) := PaperLib.LinearCode.galoisHull σ C
  have hH_le_C : H ≤ C := PaperLib.LinearCode.galoisHull_le_self σ C
  have hH_le_D : H ≤ D := PaperLib.LinearCode.galoisHull_le_galoisDual σ C
  have hD_dim : Module.finrank E D = Fintype.card ι - Module.finrank E C := by
    have h1 := σ.finrank_add_finrank_galoisDual C
    dsimp only [D] at *; omega
  let H_D : Submodule E D := H.comap D.subtype
  have hHD_map : H_D.map D.subtype = H :=
    Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])
  obtain ⟨W_D, hCompl⟩ := Submodule.exists_isCompl H_D
  let W : Submodule E (ι → E) := W_D.map D.subtype
  have hW_le_D : W ≤ D := Submodule.map_subtype_le D W_D
  have hHW_inf : H ⊓ W = ⊥ := by
    rw [← hHD_map, ← Submodule.map_inf D.subtype D.injective_subtype,
      hCompl.inf_eq_bot, Submodule.map_bot]
  have hHW_sup : H ⊔ W = D := by
    rw [← hHD_map, ← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_subtype_top]
  have hW_dim : Module.finrank E W = c := by
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq H W
    rw [hHW_sup, hHW_inf, finrank_bot, add_zero, hD_dim] at hsup_inf
    dsimp only [c, H] at *; omega
  have hW_nd : ∀ w ∈ W, (∀ z ∈ W, hermForm σ z w = 0) → w = 0 := by
    intro w hwW hall
    have hwC : w ∈ C := by
      rw [← σ.galoisDual_galoisDual hσ.involutive C, RingEquiv.mem_galoisDual]
      intro d hdD
      change d ∈ D at hdD
      rw [← hHW_sup, Submodule.mem_sup] at hdD
      rcases hdD with ⟨h, hhH, z, hzW, rfl⟩
      have hhw : hermForm σ h w = 0 :=
        (RingEquiv.mem_galoisDual σ C w).mp (hW_le_D hwW) h (hH_le_C hhH)
      change hermForm σ (h + z) w = 0
      rw [hermForm_add_left, hhw, hall z hzW, add_zero]
    have hwH : w ∈ H := PaperLib.LinearCode.mem_galoisHull.mpr ⟨hwC, hW_le_D hwW⟩
    have hw_bot : w ∈ (⊥ : Submodule E (ι → E)) := hHW_inf ▸ ⟨hwH, hwW⟩
    exact (Submodule.mem_bot E).mp hw_bot
  obtain ⟨e, heW, he_orth⟩ := exists_antiOrthonormal_family σ c W hW_dim hW_nd
  let ψ : (ι → E) → (Fin c → E) := fun v r ↦ -hermForm σ v (e r)
  have hψ_add (u v : ι → E) : ψ (u + v) = ψ u + ψ v := by
    ext r; simp only [ψ, Pi.add_apply, hermForm_add_left]; ring
  have hψ_smul (a : E) (v : ι → E) : ψ (a • v) = a • ψ v := by
    ext r; simp only [ψ, Pi.smul_apply, smul_eq_mul, hermForm_smul_left]; ring
  have hψ_H {h : ι → E} (hh : h ∈ H) : ψ h = 0 := by
    ext r
    change -hermForm σ h (e r) = 0
    rw [show hermForm σ h (e r) = 0 from
      (RingEquiv.mem_galoisDual σ C (e r)).mp (hW_le_D (heW r)) h (hH_le_C hh), neg_zero]
  have he_lin : LinearIndependent E e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hval := congrArg (fun v ↦ ψ v r) hg
    have h0 : ψ 0 r = 0 := by simp [ψ, hermForm]
    rw [h0] at hval
    have hlhs : ψ (∑ s : Fin c, g s • e s) r = g r := by
      simp only [ψ, hermForm_sum_left, hermForm_smul_left]
      have hterm (s : Fin c) : g s * hermForm σ (e s) (e r) = if s = r then -g r else 0 := by
        rw [he_orth s r]; by_cases hsr : s = r <;> simp [hsr]
      simp_rw [hterm]; simp
    exact add_eq_zero_iff_eq_neg.mp (by linear_combination hlhs.symm.trans hval) |>.trans neg_zero
  have hW_eq_span : Submodule.span E (Set.range e) = W := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr heW)) ?_
    rw [finrank_span_eq_card he_lin, Fintype.card_fin, hW_dim]
  have hd_sub_mem_C {d : ι → E} (hd : d ∈ D) :
      d - ∑ r : Fin c, ψ d r • e r ∈ C := by
    rw [← hHW_sup, Submodule.mem_sup] at hd
    rcases hd with ⟨h, hhH, w, hwW, rfl⟩
    rw [← hW_eq_span, Submodule.mem_span_range_iff_exists_fun E] at hwW
    rcases hwW with ⟨g, rfl⟩
    have hψ_eq : ψ (h + ∑ s : Fin c, g s • e s) = g := by
      rw [hψ_add, hψ_H hhH, zero_add]
      ext r
      simp only [ψ, hermForm_sum_left, hermForm_smul_left]
      have hterm (s : Fin c) : g s * hermForm σ (e s) (e r) = if s = r then -g r else 0 := by
        rw [he_orth s r]; by_cases hsr : s = r <;> simp [hsr]
      simp_rw [hterm]; simp
    rw [hψ_eq, add_sub_cancel_right]
    exact hH_le_C hhH
  have h_iso_id {d₁ d₂ : ι → E} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) :
      hermForm σ d₁ d₂ + ∑ r : Fin c, ψ d₁ r * σ (ψ d₂ r) = 0 := by
    have h0 : hermForm σ (d₁ - ∑ r : Fin c, ψ d₁ r • e r) d₂ = 0 :=
      (RingEquiv.mem_galoisDual σ C d₂).mp hd₂ _ (hd_sub_mem_C hd₁)
    rw [hermForm_sub_left, hermForm_sum_left] at h0
    have hterm (r : Fin c) :
        hermForm σ (ψ d₁ r • e r) d₂ = -(ψ d₁ r * σ (ψ d₂ r)) := by
      rw [hermForm_smul_left, ← hermForm_swap hσ.involutive d₂ (e r)]
      have hdef : hermForm σ d₂ (e r) = -ψ d₂ r := by dsimp [ψ]; ring
      rw [hdef, map_neg]; ring
    simp_rw [hterm] at h0
    rw [Finset.sum_neg_distrib, sub_neg_eq_add] at h0
    exact h0
  let emb : D →ₗ[E] ((ι ⊕ Fin c) → E) :=
    { toFun := fun d ↦ Sum.elim d.1 (ψ d.1)
      map_add' := fun d₁ d₂ ↦ by ext j; cases j <;> simp [hψ_add]
      map_smul' := fun a d ↦ by ext j; cases j <;> simp [hψ_smul] }
  have hemb_inj : Function.Injective emb := fun d₁ d₂ h ↦
    Subtype.ext (funext fun i ↦ congrFun h (Sum.inl i))
  refine ⟨LinearMap.range emb, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hemb_inj, hD_dim]
  · rw [PaperLib.LinearCode.isGaloisSelfOrthogonal_def]
    intro u hu
    rw [RingEquiv.mem_galoisDual]
    intro w hw
    rcases hu with ⟨d₂, rfl⟩
    rcases hw with ⟨d₁, rfl⟩
    rw [Fintype.sum_sum_type]
    simpa only [emb, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, hermForm]
      using h_iso_id d₁.2 d₂.2
  · intro x
    rw [RingEquiv.mem_galoisDual]
    have hiff : (∀ v ∈ LinearMap.range emb, ∑ j : ι ⊕ Fin c, v j * σ (Sum.elim x 0 j) = 0) ↔
        ∀ d ∈ D, ∑ i : ι, d i * σ (x i) = 0 := by
      constructor
      · intro hall d hd
        have h1 := hall (emb ⟨d, hd⟩) (LinearMap.mem_range_self emb ⟨d, hd⟩)
        rw [Fintype.sum_sum_type] at h1
        simpa [emb] using h1
      · rintro hall _ ⟨d, rfl⟩
        rw [Fintype.sum_sum_type]
        simpa [emb] using hall d.1 d.2
    rw [hiff, ← RingEquiv.mem_galoisDual σ D x, σ.galoisDual_galoisDual hσ.involutive C]

end IsotropicExtension

section BDHAndBell

/-- **Hermitian Brun–Devetak–Hsieh Theorem**: let `C : TauCeti.LinearCode E ι` be a nonzero
linear code of length `n = |ι|`, dimension `k = dim_E C`, and minimum distance `d ≥ 1` over a finite
field `E` with quadratic involution `σ : E ≃+* E` and fixed subfield `K₀` of size `q`. For any
parity-check matrix `H` of `C`, setting `c = Matrix.rank (H * (H.map σ)ᵀ)` (`= n - k - ℓ`)
and any finite alphabet `Q` of size `q`, there exists an `[[n, 2 * k + c - n, d; c]]_q` EAQECC on
`EAQuditSpace Q ι c`. -/
theorem brun_devetak_hsieh_eaqecc {E Q ι ρ : Type*} [Field E] [Finite E] [DecidableEq E]
    [Fintype Q] [Fintype ι] [DecidableEq ι] [Fintype ρ] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (hQ : Fintype.card Q = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)))
    {C : TauCeti.LinearCode E ι} (hC_ne : C ≠ ⊥)
    {H : Matrix ρ ι E} (hH : C.IsParityCheckMatrix H) :
    let n := Fintype.card ι
    let k := Module.finrank E C
    let d := Set.hammingMinDist (C : Set (ι → E))
    let c := (H * (H.map σ)ᵀ).rank
    ∃ Q_code : Submodule ℂ (EAQuditSpace Q ι c),
      IsEAQECC n (2 * k + c - n) d c Q_code := by
  intro n k d c
  let K₀ := (σ : E →+* E).eqLocusField (RingHom.id E)
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  have hc_eq : c = n - k - Module.finrank E (PaperLib.LinearCode.galoisHull σ C) :=
    PaperLib.LinearCode.rank_mul_map_transpose_of_isParityCheckMatrix hσ.involutive hH
  have hℓ_le_k : Module.finrank E (PaperLib.LinearCode.galoisHull σ C) ≤ k :=
    Submodule.finrank_mono (PaperLib.LinearCode.galoisHull_le_self σ C)
  have hk_le_n : k ≤ n := by
    have hle := Submodule.finrank_mono (le_top : C ≤ ⊤)
    rwa [finrank_top, Module.finrank_fintype_fun_eq_card E] at hle
  obtain ⟨D_ext, hD_dim, hD_iso, hD_dual⟩ := exists_ebit_isotropic_extension σ C
  let c₀ := n - k - Module.finrank E (PaperLib.LinearCode.galoisHull σ C)
  have hd_pos : 1 ≤ d := by
    rw [Nat.one_le_iff_ne_zero]
    intro hd0
    have hsub := Set.hammingMinDist_eq_zero_iff.mp hd0
    obtain ⟨v, hvC, hv_ne⟩ := C.exists_mem_ne_zero_of_ne_bot hC_ne
    exact hv_ne (hsub hvC C.zero_mem)
  have h2dim_le : 2 * Module.finrank E D_ext ≤ Fintype.card ι + c₀ := by
    rw [hD_dim]; dsimp only [c₀, n, k] at *; omega
  have hdist : ∀ x : ι → E, x ≠ 0 → Sum.elim x 0 ∈ σ.galoisDual D_ext →
      d ≤ hammingNorm x := by
    intro x hx_ne hx_mem
    have hxC : x ∈ C := (hD_dual x).mp hx_mem
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx_ne
  obtain ⟨Q₀, hQ₀⟩ :=
    exists_eaqecc_of_isGaloisSelfOrthogonal σ hD_iso h2dim_le hd_pos hdist
  have hlog_eq : Fintype.card ι + c₀ - 2 * Module.finrank E D_ext = 2 * k + c₀ - n := by
    rw [hD_dim]; dsimp only [c₀, n, k] at *; omega
  rw [hlog_eq] at hQ₀
  have heq_card : Fintype.card K₀ = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, hQ]
  let eQ : K₀ ≃ Q := Fintype.equivOfCardEq heq_card
  have hQ₁ : IsEAQECC n (2 * k + c₀ - n) d c₀ (Q₀.map (eaAlphabetEquiv eQ ι c₀).toLinearMap) :=
    isEAQECC_map_eaAlphabetEquiv eQ hQ₀
  exact hc_eq ▸ ⟨_, hQ₁⟩

/-- **Hermitian Brun–Devetak–Hsieh MDS Specialization**: if `C : TauCeti.LinearCode E ι` is an MDS
code and `2 * (d - 1) ≤ |ι|`, the EAQECC constructed by `brun_devetak_hsieh_eaqecc` is an MDS
EAQECC. -/
theorem brun_devetak_hsieh_mds_eaqecc {E Q ι ρ : Type*} [Field E] [Finite E] [DecidableEq E]
    [Fintype Q] [Fintype ι] [DecidableEq ι] [Fintype ρ] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (hQ : Fintype.card Q = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)))
    {C : TauCeti.LinearCode E ι} (hMDS : TauCeti.IsMDS C)
    {H : Matrix ρ ι E} (hH : C.IsParityCheckMatrix H)
    (hdn : 2 * (Set.hammingMinDist (C : Set (ι → E)) - 1) ≤ Fintype.card ι) :
    let n := Fintype.card ι
    let k := Module.finrank E C
    let d := Set.hammingMinDist (C : Set (ι → E))
    let c := (H * (H.map σ)ᵀ).rank
    ∃ Q_code : Submodule ℂ (EAQuditSpace Q ι c),
      IsMDSEAQECC n (2 * k + c - n) d c Q_code := by
  intro n k d c
  obtain ⟨Q_code, hEA⟩ := brun_devetak_hsieh_eaqecc σ hQ hMDS.ne_bot hH
  refine ⟨Q_code, (isMDSEAQECC_def _ _ _ _ _).mpr ⟨hEA, hdn, ?_⟩⟩
  have hc_eq : c = n - k - Module.finrank E (PaperLib.LinearCode.galoisHull σ C) :=
    PaperLib.LinearCode.rank_mul_map_transpose_of_isParityCheckMatrix hσ.involutive hH
  have hℓ_le_k : Module.finrank E (PaperLib.LinearCode.galoisHull σ C) ≤ k :=
    Submodule.finrank_mono (PaperLib.LinearCode.galoisHull_le_self σ C)
  have hd_pos : 1 ≤ d := ((isEAQECC_def _ _ _ _ _).mp hEA).2.2.1
  have hd_mds : k + d = n + 1 := hMDS.finrank_add_hammingMinDist
  dsimp only [n, k, d, c] at *; omega

/-- **Hermitian Hull MDS-to-MDS-EAQECC Reduction**: let `C : TauCeti.LinearCode E ι` be an `[n, k]`
MDS code over `(E, σ)` (`|K₀| = q`) with `2 * k ≤ n` (`k ≤ n / 2`) and Hermitian hull dimension
`ℓ = dim_E (PaperLib.LinearCode.galoisHull σ C)`. For any finite alphabet `Q` of size `q`, there
exists an `[[n, n - k - ℓ, k + 1; k - ℓ]]_q` MDS EAQECC on `EAQuditSpace Q ι (k - ℓ)`. -/
theorem exists_mds_eaqecc_of_hermitian_mds {E Q ι : Type*} [Field E] [Finite E] [DecidableEq E]
    [Fintype Q] [Fintype ι] [DecidableEq ι] (σ : E ≃+* E)
    [hσ : FiniteField.IsQuadraticInvolution (σ : E →+* E)]
    (hQ : Fintype.card Q = Nat.card ((σ : E →+* E).eqLocusField (RingHom.id E)))
    {C : TauCeti.LinearCode E ι} (hMDS : TauCeti.IsMDS C)
    (hk : 2 * Module.finrank E C ≤ Fintype.card ι) :
    let n := Fintype.card ι
    let k := Module.finrank E C
    let ℓ := Module.finrank E (PaperLib.LinearCode.galoisHull σ C)
    ∃ Q_code : Submodule ℂ (EAQuditSpace Q ι (k - ℓ)),
      IsMDSEAQECC n (n - k - ℓ) (k + 1) (k - ℓ) Q_code := by
  intro n k ℓ
  have hk_pos : 1 ≤ k :=
    Nat.one_le_iff_ne_zero.mpr fun hk0 ↦ hMDS.ne_bot (Submodule.finrank_eq_zero.mp hk0)
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    have hk_eq : k = n := by
      dsimp [k, n]; rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card E]
    omega
  let C' : TauCeti.LinearCode E ι := σ.galoisDual C
  have hMDS' : TauCeti.IsMDS C' := PaperLib.LinearCode.isMDS_galoisDual σ hMDS hC_ne_top
  have hk' : Module.finrank E C' = n - k := by
    have h1 := σ.finrank_add_finrank_galoisDual C
    dsimp [C', n, k] at *; omega
  have hd' : Set.hammingMinDist (C' : Set (ι → E)) = k + 1 := by
    have h1 := hMDS'.finrank_add_hammingMinDist
    rw [hk'] at h1; dsimp [n] at *; omega
  have hℓ' : Module.finrank E (PaperLib.LinearCode.galoisHull σ C') = ℓ := by
    dsimp [C', ℓ]
    rw [PaperLib.LinearCode.galoisHull_galoisDual hσ.involutive C]
  have hℓ_le_k : ℓ ≤ k := Submodule.finrank_mono (PaperLib.LinearCode.galoisHull_le_self σ C)
  obtain ⟨D_ext, hD_dim, hD_iso, hD_dual⟩ := exists_ebit_isotropic_extension σ C'
  let c' := Fintype.card ι - Module.finrank E C' -
    Module.finrank E (PaperLib.LinearCode.galoisHull σ C')
  have hc'_eq : c' = k - ℓ := by dsimp [c']; rw [hk', hℓ']; dsimp [n]; omega
  have h2dim_le : 2 * Module.finrank E D_ext ≤ Fintype.card ι + c' := by
    rw [hD_dim, hc'_eq, hk']; dsimp [n]; omega
  have hdist : ∀ x : ι → E, x ≠ 0 → Sum.elim x 0 ∈ σ.galoisDual D_ext →
      k + 1 ≤ hammingNorm x := by
    intro x hx_ne hx_mem
    have hxC' : x ∈ C' := (hD_dual x).mp hx_mem
    rw [← hd']
    exact Set.hammingMinDist_le_hammingNorm C'.zero_mem hxC' hx_ne
  let K₀ := (σ : E →+* E).eqLocusField (RingHom.id E)
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  obtain ⟨Q₀, hQ₀⟩ := exists_eaqecc_of_isGaloisSelfOrthogonal σ hD_iso h2dim_le (by omega) hdist
  have hlog : Fintype.card ι + c' - 2 * Module.finrank E D_ext = n - k - ℓ := by
    rw [hD_dim, hc'_eq, hk']; dsimp [n]; omega
  rw [hlog] at hQ₀
  let eQ : K₀ ≃ Q := Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, hQ])
  have hEA : IsEAQECC n (n - k - ℓ) (k + 1) c' (Q₀.map (eaAlphabetEquiv eQ ι c').toLinearMap) :=
    isEAQECC_map_eaAlphabetEquiv eQ hQ₀
  have hMDS_EA : IsMDSEAQECC n (n - k - ℓ) (k + 1) c'
      (Q₀.map (eaAlphabetEquiv eQ ι c').toLinearMap) :=
    (isMDSEAQECC_def _ _ _ _ _).mpr ⟨hEA, by dsimp [n]; omega, by omega⟩
  exact hc'_eq ▸ ⟨_, hMDS_EA⟩

/-- Extremal characterization `k - ℓ = 0 ↔ PaperLib.LinearCode.IsGaloisSelfOrthogonal σ C`
(`c = 0` stabilizer regime). -/
theorem ebit_count_eq_zero_iff_isGaloisSelfOrthogonal {E ι : Type*} [Field E] [Fintype ι]
    (σ : E ≃+* E) (C : TauCeti.LinearCode E ι) :
    Module.finrank E C - Module.finrank E (PaperLib.LinearCode.galoisHull σ C) = 0 ↔
      PaperLib.LinearCode.IsGaloisSelfOrthogonal σ C := by
  have hle : Module.finrank E (PaperLib.LinearCode.galoisHull σ C) ≤ Module.finrank E C :=
    Submodule.finrank_mono (PaperLib.LinearCode.galoisHull_le_self σ C)
  rw [← PaperLib.LinearCode.finrank_galoisHull_eq_finrank_iff_isGaloisSelfOrthogonal σ C]
  omega

/-- Extremal characterization `k - ℓ = k ↔ Submodule.IsGaloisLCD σ C` for nonzero codes
(`c = k` Hermitian LCD regime). -/
theorem ebit_count_eq_finrank_iff_isGaloisLCD {E ι : Type*} [Field E] [Fintype ι]
    (σ : E ≃+* E) {C : TauCeti.LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank E C - Module.finrank E (PaperLib.LinearCode.galoisHull σ C) =
      Module.finrank E C ↔ Submodule.IsGaloisLCD σ C := by
  have hk_pos : 1 ≤ Module.finrank E C :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hC (Submodule.finrank_eq_zero.mp h0)
  have hle : Module.finrank E (PaperLib.LinearCode.galoisHull σ C) ≤ Module.finrank E C :=
    Submodule.finrank_mono (PaperLib.LinearCode.galoisHull_le_self σ C)
  rw [PaperLib.LinearCode.isGaloisLCD_iff_finrank_eq_zero σ C]
  omega

private def bellCodeVec (q : ℕ) (s : ZMod q) : EAQuditSpace (ZMod q) (Fin 2) 1 :=
  let normC : ℂ := ((Real.sqrt (q : ℝ) : ℝ) : ℂ)⁻¹
  WithLp.toLp 2 fun cfg ↦
    if cfg (Sum.inr 0) = s ∧ cfg (Sum.inl 1) = cfg (Sum.inl 0) + s then normC else 0

private lemma star_bellNormC_mul (q : ℕ) (hq : 1 < q) :
    let normC : ℂ := ((Real.sqrt (q : ℝ) : ℝ) : ℂ)⁻¹
    star normC * normC = ((q : ℂ)⁻¹) := by
  intro normC
  dsimp only [normC]
  rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

private lemma inner_bellCodeVec {q : ℕ} [NeZero q] (hq : 1 < q) (s₁ s₂ : ZMod q) :
    inner ℂ (bellCodeVec q s₁) (bellCodeVec q s₂) = if s₁ = s₂ then 1 else 0 := by
  have hnorm_sq := star_bellNormC_mul q hq
  dsimp only at hnorm_sq
  rw [PiLp.inner_apply]
  by_cases hs : s₁ = s₂
  · subst hs; rw [ite_eq_left rfl]
    let embX : ZMod q ↪ ((Fin 2 ⊕ Fin 1) → ZMod q) :=
      ⟨fun x ↦ Sum.elim (fun i : Fin 2 ↦ if i = 0 then x else x + s₁) (fun _ ↦ s₁),
        fun x₁ x₂ h ↦ by simpa using congrFun h (Sum.inl 0)⟩
    have hsub_zero : ∀ cfg ∈ (Finset.univ : Finset ((Fin 2 ⊕ Fin 1) → ZMod q)),
        cfg ∉ (Finset.univ : Finset (ZMod q)).map embX →
        inner ℂ ((bellCodeVec q s₁).ofLp cfg) ((bellCodeVec q s₁).ofLp cfg) = 0 := by
      intro cfg _ hnot
      have hcond : ¬ (cfg (Sum.inr 0) = s₁ ∧ cfg (Sum.inl 1) = cfg (Sum.inl 0) + s₁) := by
        rintro ⟨hb0, ha1⟩; apply hnot; rw [Finset.mem_map]
        refine ⟨cfg (Sum.inl 0), Finset.mem_univ _, ?_⟩
        ext j; cases j with
        | inl i =>
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
          · rfl
          · exact ha1.symm
        | inr r =>
          have hr : r = 0 := Subsingleton.elim r 0
          subst hr; exact hb0.symm
      simp [bellCodeVec, hcond]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub_zero, Finset.sum_map]
    have hterm (x : ZMod q) :
        inner ℂ ((bellCodeVec q s₁).ofLp (embX x)) ((bellCodeVec q s₁).ofLp (embX x)) =
          (q : ℂ)⁻¹ := by
      have hc : (embX x) (Sum.inr 0) = s₁ ∧ (embX x) (Sum.inl 1) = (embX x) (Sum.inl 0) + s₁ :=
        ⟨rfl, rfl⟩
      rw [RCLike.inner_apply, ← RCLike.star_def]
      dsimp only [bellCodeVec]
      rw [ite_eq_left hc, mul_comm, hnorm_sq]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun cfg _ ↦ ?_
    rw [RCLike.inner_apply, ← RCLike.star_def]
    dsimp only [bellCodeVec]
    by_cases h1 : cfg (Sum.inr 0) = s₁ ∧ cfg (Sum.inl 1) = cfg (Sum.inl 0) + s₁
    · have h2 : ¬ (cfg (Sum.inr 0) = s₂ ∧ cfg (Sum.inl 1) = cfg (Sum.inl 0) + s₂) :=
        fun hc ↦ hs (h1.1.symm.trans hc.1)
      rw [ite_eq_right h2, zero_mul]
    · rw [ite_eq_right h1, star_zero, mul_zero]

private lemma inner_channelMatrixUnitOp_singleton_bellCodeVec {q : ℕ} [NeZero q] (hq : 1 < q)
    (i₀ : Fin 2)
    (x₀ y₀ : ({i₀} : Finset (Fin 2)).map ⟨(Sum.inl : Fin 2 → Fin 2 ⊕ Fin 1), Sum.inl_injective⟩ →
      ZMod q) :
    ∃ μ : ℂ, ∀ s₁ s₂ : ZMod q,
      inner ℂ (bellCodeVec q s₁)
        (channelMatrixUnitOp (c := 1) {i₀} x₀ y₀ (bellCodeVec q s₂)) =
      μ * if s₁ = s₂ then 1 else 0 := by
  have hi₀T : (Sum.inl i₀ : Fin 2 ⊕ Fin 1) ∈
      ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  let a₀ : ZMod q := x₀ ⟨Sum.inl i₀, hi₀T⟩
  let b₀ : ZMod q := y₀ ⟨Sum.inl i₀, hi₀T⟩
  have hnorm_sq := star_bellNormC_mul q hq
  dsimp only at hnorm_sq
  refine ⟨if a₀ = b₀ then (q : ℂ)⁻¹ else 0, fun s₁ s₂ ↦ ?_⟩
  rw [channelMatrixUnitOp_def, inner_eaMatOp]
  by_cases hs : s₁ = s₂
  · subst hs; rw [ite_eq_left rfl, mul_one]
    let cfg₀ : (Fin 2 ⊕ Fin 1) → ZMod q :=
      if i₀ = 0 then
        Sum.elim (fun i : Fin 2 ↦ if i = 0 then a₀ else a₀ + s₁) (fun _ ↦ s₁)
      else
        Sum.elim (fun i : Fin 2 ↦ if i = 0 then a₀ - s₁ else a₀) (fun _ ↦ s₁)
    by_cases hab : a₀ = b₀
    · rw [ite_eq_left hab, Finset.sum_eq_single cfg₀]
      · rw [Finset.sum_eq_single cfg₀]
        · have hc_b : cfg₀ (Sum.inr 0) = s₁ ∧ cfg₀ (Sum.inl 1) = cfg₀ (Sum.inl 0) + s₁ := by
            rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;> simp [cfg₀]
          have hc_u : (∀ j, j ∉ ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
              cfg₀ j = cfg₀ j) ∧
              (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ cfg₀ j.1) = x₀ ∧
              (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ cfg₀ j.1) =
                y₀ := by
            refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
            · ext ⟨j, hj⟩
              have hjeq : j = Sum.inl i₀ := by simpa using hj
              subst hjeq
              rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;> simp [cfg₀, a₀]
            · ext ⟨j, hj⟩
              have hjeq : j = Sum.inl i₀ := by simpa using hj
              subst hjeq
              change cfg₀ (Sum.inl i₀) = b₀
              rw [← hab]
              rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl <;> simp [cfg₀, a₀]
          dsimp only [bellCodeVec]
          rw [Matrix.of_apply, ite_eq_left hc_b, ite_eq_left hc_u, mul_one, hnorm_sq]
        · intro y _ hy
          dsimp only [bellCodeVec]
          by_cases hy_b : y (Sum.inr 0) = s₁ ∧ y (Sum.inl 1) = y (Sum.inl 0) + s₁
          · have hnot_u : ¬ ((∀ j, j ∉ ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
                cfg₀ j = y j) ∧
                (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ cfg₀ j.1) = x₀ ∧
                (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ y j.1) =
                  y₀) := by
              rintro ⟨_, _, hy0⟩; apply hy; ext j
              have hy_i0 : y (Sum.inl i₀) = a₀ := by
                have h1 : y (Sum.inl i₀) = b₀ := congrFun hy0 ⟨Sum.inl i₀, hi₀T⟩
                exact h1.trans hab.symm
              rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl
              · cases j with
                | inl k =>
                  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
                    simp [cfg₀, hy_i0, hy_b.2]
                | inr r =>
                  have hr : r = 0 := Subsingleton.elim r 0
                  subst hr; simp [cfg₀, hy_b.1]
              · cases j with
                | inl k =>
                  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
                  · have : y (Sum.inl 0) = a₀ - s₁ := by linear_combination -hy_b.2 + hy_i0
                    simp [cfg₀, this]
                  · simp [cfg₀, hy_i0]
                | inr r =>
                  have hr : r = 0 := Subsingleton.elim r 0
                  subst hr; simp [cfg₀, hy_b.1]
            rw [Matrix.of_apply, ite_eq_right hnot_u, mul_zero, zero_mul]
          · rw [ite_eq_right hy_b, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        dsimp only [bellCodeVec]
        by_cases hx_b : x (Sum.inr 0) = s₁ ∧ x (Sum.inl 1) = x (Sum.inl 0) + s₁
        · have hnot_u : ¬ ((∀ j, j ∉ ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
              x j = y j) ∧
              (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ x j.1) = x₀ ∧
              (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ y j.1) = y₀) := by
            rintro ⟨_, hx0, _⟩; apply hx; ext j
            have hx_i0 : x (Sum.inl i₀) = a₀ := congrFun hx0 ⟨Sum.inl i₀, hi₀T⟩
            rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl
            · cases j with
              | inl k =>
                rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
                  simp [cfg₀, hx_i0, hx_b.2]
              | inr r =>
                have hr : r = 0 := Subsingleton.elim r 0
                subst hr; simp [cfg₀, hx_b.1]
            · cases j with
              | inl k =>
                rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
                · have : x (Sum.inl 0) = a₀ - s₁ := by linear_combination -hx_b.2 + hx_i0
                  simp [cfg₀, this]
                · simp [cfg₀, hx_i0]
              | inr r =>
                have hr : r = 0 := Subsingleton.elim r 0
                subst hr; simp [cfg₀, hx_b.1]
          rw [Matrix.of_apply, ite_eq_right hnot_u, mul_zero, zero_mul]
        · rw [ite_eq_right hx_b, star_zero, zero_mul, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right hab]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only [bellCodeVec]
      by_cases hx_b : x (Sum.inr 0) = s₁ ∧ x (Sum.inl 1) = x (Sum.inl 0) + s₁
      · by_cases hy_b : y (Sum.inr 0) = s₁ ∧ y (Sum.inl 1) = y (Sum.inl 0) + s₁
        · have hnot_u : ¬ ((∀ j, j ∉ ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
              x j = y j) ∧
              (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ x j.1) = x₀ ∧
              (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ y j.1) = y₀) := by
            rintro ⟨hout, hx0, hy0⟩
            have hx_i0 : x (Sum.inl i₀) = a₀ := congrFun hx0 ⟨Sum.inl i₀, hi₀T⟩
            have hy_i0 : y (Sum.inl i₀) = b₀ := congrFun hy0 ⟨Sum.inl i₀, hi₀T⟩
            apply hab
            rcases Fin.exists_fin_two.mp ⟨i₀, rfl⟩ with rfl | rfl
            · have h1_out : x (Sum.inl 1) = y (Sum.inl 1) := hout (Sum.inl 1) (by simp)
              linear_combination -hx_i0 + hy_i0 - hx_b.2 + hy_b.2 + h1_out
            · have h0_out : x (Sum.inl 0) = y (Sum.inl 0) := hout (Sum.inl 0) (by simp)
              linear_combination -hx_i0 + hy_i0 + hx_b.2 - hy_b.2 + h0_out
          rw [Matrix.of_apply, ite_eq_right hnot_u, mul_zero, zero_mul]
        · rw [ite_eq_right hy_b, mul_zero]
      · rw [ite_eq_right hx_b, star_zero, zero_mul, zero_mul]
  · rw [ite_eq_right hs, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp only [bellCodeVec]
    by_cases hx_b : x (Sum.inr 0) = s₁ ∧ x (Sum.inl 1) = x (Sum.inl 0) + s₁
    · by_cases hy_b : y (Sum.inr 0) = s₂ ∧ y (Sum.inl 1) = y (Sum.inl 0) + s₂
      · have hnot_u : ¬ ((∀ j, j ∉ ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
            x j = y j) ∧
            (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ x j.1) = x₀ ∧
            (fun j : ({i₀} : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ ↦ y j.1) = y₀) := by
          rintro ⟨hout, _, _⟩
          have hebit : x (Sum.inr 0) = y (Sum.inr 0) := hout (Sum.inr 0) (by simp)
          exact hs (hx_b.1.symm.trans (hebit.trans hy_b.1))
        rw [Matrix.of_apply, ite_eq_right hnot_u, mul_zero, zero_mul]
      · rw [ite_eq_right hy_b, mul_zero]
    · rw [ite_eq_right hx_b, star_zero, zero_mul, zero_mul]

/-- **Universal `[[2, 1, 2; 1]]_q` Entangled Bell Code**: for **every** finite alphabet `Q` with
`1 < Fintype.card Q` (`q ≥ 2`), there exists an `[[2, 1, 2; 1]]_q` MDS EAQECC on
`EAQuditSpace Q (Fin 2) 1`, spanned by the `q` orthonormal generalized Bell-protected logical states
`|ψ_s⟩ = q^{-1/2} ∑_{x ∈ ℤ/qℤ} |x, x + s⟩_A ⊗ |s⟩_B`. -/
theorem exists_mds_eaqecc_two_one_two_one {Q : Type*} [Fintype Q]
    (hq : 1 < Fintype.card Q) :
    ∃ C : Submodule ℂ (EAQuditSpace Q (Fin 2) 1),
      IsMDSEAQECC 2 1 2 1 C := by
  let q := Fintype.card Q
  let _ : NeZero q := ⟨by omega⟩
  let eQ : ZMod q ≃ Q := (Fintype.equivOfCardEq (by simp [q])).symm
  have hbell_orth : Orthonormal ℂ (bellCodeVec q) :=
    orthonormal_iff_ite.mpr (inner_bellCodeVec hq)
  let C₀ : Submodule ℂ (EAQuditSpace (ZMod q) (Fin 2) 1) :=
    Submodule.span ℂ (Set.range (bellCodeVec q))
  have hC₀_dim : Module.finrank ℂ C₀ = q ^ 1 := by
    rw [pow_one, finrank_span_eq_card hbell_orth.linearIndependent, ZMod.card]
  have hC₀_det : DetectsChannelErrors 1 C₀ := by
    rw [detectsChannelErrors_def]
    intro S hS E_op hE_op
    let T : Finset (Fin 2 ⊕ Fin 1) := S.map ⟨Sum.inl, Sum.inl_injective⟩
    have hunit (x₀ y₀ : T → ZMod q) :
        ∃ μ : ℂ, ∀ u ∈ C₀, ∀ v ∈ C₀,
          inner ℂ u (channelMatrixUnitOp (c := 1) S x₀ y₀ v) = μ * inner ℂ u v := by
      have hbasis_pair : ∃ μ : ℂ, ∀ s₁ s₂ : ZMod q,
          inner ℂ (bellCodeVec q s₁)
            (channelMatrixUnitOp (c := 1) S x₀ y₀ (bellCodeVec q s₂)) =
          μ * if s₁ = s₂ then 1 else 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with hS0 | hS1
        · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
          subst hSe
          refine ⟨1, fun s₁ s₂ ↦ ?_⟩
          have hU1 : channelMatrixUnitOp (c := 1) ∅ x₀ y₀ = LinearMap.id := by
            apply Function.LeftInverse.injective eaMatOp_eaOpMat
            ext x y
            rw [channelMatrixUnitOp_def, eaOpMat_eaMatOp, eaOpMat_apply, Matrix.of_apply]
            by_cases hxy : x = y
            · subst hxy
              have hall : (∀ j, j ∉ (∅ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
                  x j = x j) ∧ (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ x j.1) = y₀ :=
                ⟨fun _ _ ↦ rfl, funext fun ⟨_, hj⟩ ↦ by simp [T] at hj,
                  funext fun ⟨_, hj⟩ ↦ by simp [T] at hj⟩
              rw [ite_eq_left hall]; simp
            · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
              have hnot : ¬ ((∀ j, j ∉ (∅ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩ →
                  x j = y j) ∧
                  (fun j : T ↦ x j.1) = x₀ ∧ (fun j : T ↦ y j.1) = y₀) :=
                fun hc ↦ hj₀ (hc.1 j₀ (by simp))
              rw [ite_eq_right hnot, LinearMap.id_apply]; simp [hxy]
          rw [hU1, LinearMap.id_apply, inner_bellCodeVec hq, one_mul]
        · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hS1
          exact inner_channelMatrixUnitOp_singleton_bellCodeVec hq i₀ x₀ y₀
      obtain ⟨μ, hμ⟩ := hbasis_pair
      refine ⟨μ, fun u hu v hv ↦ ?_⟩
      rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hu hv
      rcases hu with ⟨cu, rfl⟩; rcases hv with ⟨cv, rfl⟩
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        hμ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
      rw [inner_bellCodeVec hq]; ring
    obtain ⟨coeff, rfl⟩ := eq_sum_channelMatrixUnitOp hE_op
    choose μ_xy hμ_xy using hunit
    refine ⟨∑ x₀ : T → ZMod q, ∑ y₀ : T → ZMod q, coeff x₀ y₀ * μ_xy x₀ y₀, fun u hu v hv ↦ ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ by
      rw [hμ_xy x₀ y₀ u hu v hv, mul_assoc]
  have hEA₀ : IsEAQECC 2 1 2 1 C₀ :=
    (isEAQECC_def 2 1 2 1 C₀).mpr ⟨by rw [ZMod.card]; exact hq, by simp, by omega,
      by rw [ZMod.card]; exact hC₀_dim, hC₀_det⟩
  have hMDS₀ : IsMDSEAQECC 2 1 2 1 C₀ :=
    (isMDSEAQECC_def 2 1 2 1 C₀).mpr ⟨hEA₀, by omega, by omega⟩
  exact ⟨C₀.map (eaAlphabetEquiv eQ (Fin 2) 1).toLinearMap,
    isMDSEAQECC_map_eaAlphabetEquiv eQ hMDS₀⟩

end BDHAndBell

end EntanglementAssisted

end
