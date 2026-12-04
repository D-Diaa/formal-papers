module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.Severi

/-!
# Unimodular Orthogonal Extension and Mukai Twist Factorization

This module develops general, domain-agnostic lattice-theoretic and Mukai-vector isometry
infrastructure over `TauCeti.IntegralLattice`, `LinearMap.BilinForm`, and `R × L × R`:

1. **Unimodular integral lattice primitivity and orthogonal extension uniqueness**:
   primitive integral lattice vectors (`IsPrimitiveLatticeVec`), existence of a dual pairing vector
   (`exists_integralForm_eq_one_of_isPrimitive`), sign rigidity on `v` for isometries fixing
   $v^\perp$ (`isometry_apply_self_eq_or_neg_of_eq_on_ortho`), uniqueness of orthogonal extensions
   between two integral lattices $f_1, f_2 : L_1 \xrightarrow{\sim} L_2$ when
   $\exists u,\, \langle v, u \rangle = 1$ and $|v^2| \ge 3$
   (`isometry_eq_of_eq_on_ortho_of_pairing_one`, `isometry_eq_of_eq_on_ortho_of_isPrimitive`,
   `isometry_eq_of_eq_on_ortho_of_four_le_norm`), and sharpness at norm `2` via
   `sphericalMukaiReflection_eq_self_of_ortho`, `sphericalMukaiReflection_ne_id`, and
   `exists_integralLattice_isometry_fixing_ortho_neg_self`.
2. **Exponential Mukai shifts, diagonal twist, canonical isometry factorization, and integral
   twist normalization**:
   the exponential Mukai vector $e^\gamma = (1, \gamma, B(\gamma, \gamma)/2)$ (`mukaiExp`), the
   exponential shift operator $T_\gamma = \exp(\gamma \cdot)$ (`mukaiExpShift`,
   `mukaiExpShiftEquiv`, `mukaiExpShiftIsometryEquiv`), the diagonal twist
   `(r, l, s) ↦ (s, -l, r)` (`mukaiDiagonalTwist`) and its identification with the spherical
   reflection in `(1, 0, -1)` composed with `mukaiDual`, the canonical factorization theorem
   `mukaiIsometry_canonical_decomposition` for any isometry mapping
   $r_0 e^\gamma \mapsto (0, 0, 1)$, the Mukai vector shift decomposition (`mukaiDelta`,
   `mukaiExpShift_decomp`, `mukaiQuadNorm_eq_delta_shiftedDegree`), and integral twist
   factorization (`mukaiIsometry_restrict_of_fixes_point_and_structSheaf`,
   `mukaiIsometry_twist_factorization_of_fixes_point`) over symmetric bilinear forms.
3. **Concrete `[Nontrivial]` witnesses**:
   primitivity and uniqueness vs. norm-`2` reflection sharpness on `mukaiLattice`.

## Main declarations

* `AlgebraicGeometry.IsPrimitiveLatticeVec`,
  `AlgebraicGeometry.exists_integralForm_eq_one_of_isPrimitive`,
  `AlgebraicGeometry.isometry_apply_self_eq_or_neg_of_eq_on_ortho`,
  `AlgebraicGeometry.isometry_eq_of_eq_on_ortho_of_pairing_one`,
  `AlgebraicGeometry.isometry_eq_of_eq_on_ortho_of_isPrimitive`,
  `AlgebraicGeometry.isometry_eq_of_eq_on_ortho_of_four_le_norm`,
  `AlgebraicGeometry.sphericalMukaiReflection_eq_self_of_ortho`,
  `AlgebraicGeometry.sphericalMukaiReflection_ne_id`,
  `AlgebraicGeometry.exists_integralLattice_isometry_fixing_ortho_neg_self`.
* `AlgebraicGeometry.mukaiExp`, `AlgebraicGeometry.mukaiExpShift`,
  `AlgebraicGeometry.mukaiExpShiftEquiv`, `AlgebraicGeometry.mukaiExpShiftIsometryEquiv`,
  `AlgebraicGeometry.mukaiDiagonalTwist`,
  `AlgebraicGeometry.mukaiDiagonalTwist_mukaiDual_eq_sphericalReflection`,
  `AlgebraicGeometry.mukaiIsometry_canonical_decomposition`,
  `AlgebraicGeometry.mukaiDelta`, `AlgebraicGeometry.mukaiShiftedDegree`,
  `AlgebraicGeometry.mukaiExpShift_decomp`,
  `AlgebraicGeometry.mukaiQuadNorm_eq_delta_shiftedDegree`,
  `AlgebraicGeometry.mukaiBilinForm_mukaiExp_eq_neg_shiftedDegree`,
  `AlgebraicGeometry.mukaiIsometry_restrict_of_fixes_point_and_structSheaf`,
  `AlgebraicGeometry.mukaiIsometry_twist_factorization_of_fixes_point`.
-/

@[expose] public section

open TauCeti TauCeti.IntegralLattice

namespace AlgebraicGeometry

/-! ### 1. Unimodular integral lattice primitivity and orthogonal extension uniqueness -/

section UnimodularOrthogonalExtension

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma exists_smul_eq_of_isUnimodular' {L : IntegralLattice V} (hUni : L.IsUnimodular)
    {m : ℤ} {w : L} (hdvd : ∀ y : L, m ∣ L.integralForm w y) : ∃ z : L, m • z = w := by
  let _ : L.IsNondegenerate := ⟨hUni.nondegenerate⟩
  have hbij := L.isUnimodular_iff_integralForm_bijective.mp hUni
  obtain ⟨z, hz⟩ := hbij.2
    { toFun := fun y ↦ L.integralForm w y / m
      map_add' := fun y₁ y₂ ↦ by rw [map_add, Int.add_ediv_of_dvd_left (hdvd y₁)]
      map_smul' := fun c y ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact Int.mul_ediv_assoc c (hdvd y) }
  refine ⟨z, hbij.1 <| LinearMap.ext fun y ↦ ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, DFunLike.congr_fun hz y]
  exact Int.mul_ediv_cancel' (hdvd y)

private lemma eq_of_zsmul_eq_integralLattice' {L : IntegralLattice V} {m : ℤ} (hm : m ≠ 0)
    {z₁ z₂ : L} (h : m • z₁ = m • z₂) : z₁ = z₂ :=
  Subtype.ext <| smul_right_injective V (Int.cast_ne_zero.mpr hm) <|
    (show (m : ℚ) • (z₁ : V) = (m : ℚ) • (z₂ : V) by
      simpa only [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul] using
        congrArg Subtype.val h)

/-- A vector `v` in an integral lattice `L` is **primitive** if `v ≠ 0` and the only integer
divisors `n : ℤ` with `v = n • w` for some `w : L` are units (`±1`). -/
def IsPrimitiveLatticeVec (L : IntegralLattice V) (v : L) : Prop :=
  v ≠ 0 ∧ ∀ (n : ℤ) (w : L), n • w = v → IsUnit n

/-- Definitional unfolding of `IsPrimitiveLatticeVec`. -/
theorem isPrimitiveLatticeVec_def (L : IntegralLattice V) (v : L) :
    IsPrimitiveLatticeVec L v = (v ≠ 0 ∧ ∀ (n : ℤ) (w : L), n • w = v → IsUnit n) := rfl

@[simp, grind =] theorem isPrimitiveLatticeVec_iff (L : IntegralLattice V) (v : L) :
    IsPrimitiveLatticeVec L v ↔ v ≠ 0 ∧ ∀ (n : ℤ) (w : L), n • w = v → IsUnit n := Iff.rfl

/-- The zero vector of an integral lattice is never primitive. -/
theorem not_isPrimitiveLatticeVec_zero (L : IntegralLattice V) :
    ¬ IsPrimitiveLatticeVec L 0 := fun h ↦ h.1 rfl

/-- Negating a lattice vector preserves primitivity. -/
theorem isPrimitiveLatticeVec_neg_iff (L : IntegralLattice V) (v : L) :
    IsPrimitiveLatticeVec L (-v) ↔ IsPrimitiveLatticeVec L v := by
  refine ⟨fun ⟨hne, hdiv⟩ ↦ ⟨neg_ne_zero.mp hne, fun n w hnw ↦ hdiv n (-w) (by simp [hnw])⟩,
    fun ⟨hne, hdiv⟩ ↦ ⟨neg_ne_zero.mpr hne, fun n w hnw ↦
      hdiv n (-w) (by rw [smul_neg, hnw, neg_neg])⟩⟩

/-- Every unimodular integral lattice admits a dual vector `u : L` with `⟨v, u⟩ = 1` for any
primitive vector `v : L`. -/
theorem exists_integralForm_eq_one_of_isPrimitive {L : IntegralLattice V} (hUni : L.IsUnimodular)
    {v : L} (hv : IsPrimitiveLatticeVec L v) : ∃ u : L, L.integralForm v u = 1 := by
  let I : Ideal ℤ := LinearMap.range (L.integralForm v)
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hdvd : ∀ x : L, d ∣ L.integralForm v x := fun x ↦
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := exists_smul_eq_of_isUnimodular' hUni hdvd
  have hdUnit : IsUnit d := hv.2 d w hw
  have h1mem : (1 : ℤ) ∈ I := by
    obtain ⟨u, hu⟩ := hdUnit.exists_right_inv
    rw [← hu, mul_comm]
    exact I.smul_mem u (Submodule.IsPrincipal.generator_mem I)
  exact h1mem

/-- On a nondegenerate integral lattice `L`, any `ℤ`-linear isometry `g` preserving
`L.integralForm` and fixing $v^\perp$ pointwise for a non-isotropic vector `v`
(`L.integralForm v v ≠ 0`) must send `v` to `v` or `-v`. -/
theorem isometry_apply_self_eq_or_neg_of_eq_on_ortho {L : IntegralLattice V}
    (hN : L.IsNondegenerate) {v : L} (hv : L.integralForm v v ≠ 0) (g : L ≃ₗ[ℤ] L)
    (hg : ∀ x y : L, L.integralForm (g x) (g y) = L.integralForm x y)
    (hfix : ∀ y ∈ L.integralForm.primitiveSubmodule v, g y = y) :
    g v = v ∨ g v = -v := by
  have hsym := L.isSymm_integralForm
  have hNform : L.integralForm.Nondegenerate :=
    (nondegenerate_integralForm_iff L).mpr hN.nondegenerate
  let a : ℤ := L.integralForm v v
  let b : ℤ := L.integralForm v (g v)
  have hproj : ∀ x : L, a • x - L.integralForm v x • v ∈ L.integralForm.primitiveSubmodule v :=
    fun x ↦ by
      simpa only [LinearMap.BilinForm.primitiveProjection_apply] using
        L.integralForm.primitiveProjection_mem_primitiveSubmodule v x
  have hgv_ortho : ∀ y ∈ L.integralForm.primitiveSubmodule v, L.integralForm (g v) y = 0 := by
    intro y hy
    rw [← hfix y hy, hg v y]
    exact LinearMap.BilinForm.mem_primitiveSubmodule_iff.mp hy
  have hlin : a • g v = b • v := by
    apply sub_eq_zero.mp
    refine hNform.1 (a • g v - b • v) fun x ↦ ?_
    have h0 : L.integralForm (g v) (a • x - L.integralForm v x • v) = 0 := hgv_ortho _ (hproj x)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym.eq (g v) v] at h0 ⊢
    change a * L.integralForm (g v) x - b * L.integralForm v x = 0
    have h0' : a * L.integralForm (g v) x - L.integralForm v x * b = 0 := h0
    linarith
  have hnorm : a ^ 2 * a = b ^ 2 * a := by
    have h1 := congrArg (fun z ↦ L.integralForm z z) hlin
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hg v v] at h1
    change a * (a * a) = b * (b * a) at h1
    linarith
  have hab : b = a ∨ b = -a := by
    have hsq : b ^ 2 = a ^ 2 := mul_right_cancel₀ hv (by linarith)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hab with hba | hba
  · left
    exact eq_of_zsmul_eq_integralLattice' hv (by rw [hlin, hba])
  · right
    exact eq_of_zsmul_eq_integralLattice' hv (by rw [hlin, hba, neg_smul, smul_neg])

/-- **Orthogonal extension uniqueness on integral lattices.** Given integral lattices `L₁` and `L₂`
with `L₁` nondegenerate, if `v : L₁` satisfies `3 ≤ |L₁.integralForm v v|` and admits `u : L₁`
with `L₁.integralForm v u = 1`, then two isometries `f₁, f₂ : L₁ ≃ₗ[ℤ] L₂` agreeing pointwise on
$v^\perp$ must be equal on all of `L₁`. -/
theorem isometry_eq_of_eq_on_ortho_of_pairing_one {V₂ : Type*} [AddCommGroup V₂] [Module ℚ V₂]
    {L₁ : IntegralLattice V} {L₂ : IntegralLattice V₂} (hN : L₁.IsNondegenerate) {v : L₁}
    (hu : ∃ u : L₁, L₁.integralForm v u = 1) (hnorm : 3 ≤ |L₁.integralForm v v|)
    (f₁ f₂ : L₁ ≃ₗ[ℤ] L₂)
    (hf₁ : ∀ x y : L₁, L₂.integralForm (f₁ x) (f₁ y) = L₁.integralForm x y)
    (hf₂ : ∀ x y : L₁, L₂.integralForm (f₂ x) (f₂ y) = L₁.integralForm x y)
    (hagree : ∀ y ∈ L₁.integralForm.primitiveSubmodule v, f₁ y = f₂ y) : f₁ = f₂ := by
  let a : ℤ := L₁.integralForm v v
  have ha_ne : a ≠ 0 := by intro h0; simp [a, h0] at hnorm
  let g : L₁ ≃ₗ[ℤ] L₁ := f₁.trans f₂.symm
  have hg : ∀ x y : L₁, L₁.integralForm (g x) (g y) = L₁.integralForm x y := fun x y ↦ by
    change L₁.integralForm (f₂.symm (f₁ x)) (f₂.symm (f₁ y)) = L₁.integralForm x y
    rw [← hf₂ (f₂.symm (f₁ x)) (f₂.symm (f₁ y)), f₂.apply_symm_apply, f₂.apply_symm_apply, hf₁]
  have hfix : ∀ y ∈ L₁.integralForm.primitiveSubmodule v, g y = y := fun y hy ↦ by
    change f₂.symm (f₁ y) = y
    rw [hagree y hy, f₂.symm_apply_apply]
  have hgv : g v = v := by
    rcases isometry_apply_self_eq_or_neg_of_eq_on_ortho hN ha_ne g hg hfix with hpos | hneg
    · exact hpos
    · exfalso
      obtain ⟨u, hu1⟩ := hu
      have hproj : a • u - v ∈ L₁.integralForm.primitiveSubmodule v := by
        simpa only [LinearMap.BilinForm.primitiveProjection_apply, hu1, one_smul] using
          L₁.integralForm.primitiveProjection_mem_primitiveSubmodule v u
      have hfix_p : g (a • u - v) = a • u - v := hfix _ hproj
      rw [map_sub, map_zsmul, hneg, sub_neg_eq_add] at hfix_p
      have h2v : a • (g u - u) = (-2 : ℤ) • v := by
        rw [smul_sub]
        have : a • g u - a • u = -v - v := by
          have := congrArg (fun z ↦ z - a • u - v) hfix_p
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        rw [this]
        have h2 : (-2 : ℤ) • v = -v - v := by
          rw [show (-2 : ℤ) = -1 + -1 by decide, add_smul, neg_smul, one_smul, sub_eq_add_neg]
        exact h2.symm
      have hdvd : a ∣ (-2 : ℤ) := by
        have hp := congrArg (fun z ↦ L₁.integralForm z u) h2v
        simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, hu1, mul_one] at hp
        exact ⟨L₁.integralForm (g u - u) u, hp.symm⟩
      have habs : |a| ≤ 2 := by
        have hdvd2 : a ∣ (2 : ℤ) := by simpa using dvd_neg.mp hdvd
        have hnat : a.natAbs ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa using hdvd2)
        have hle : a.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hnat
        rw [← Int.natCast_natAbs]
        exact_mod_cast hle
      linarith
  have hgid : ∀ x : L₁, g x = x := fun x ↦ by
    apply eq_of_zsmul_eq_integralLattice' ha_ne
    have hmem : a • x - L₁.integralForm v x • v ∈ L₁.integralForm.primitiveSubmodule v := by
      simpa only [LinearMap.BilinForm.primitiveProjection_apply] using
        L₁.integralForm.primitiveProjection_mem_primitiveSubmodule v x
    have hfix_x : g (a • x - L₁.integralForm v x • v) = a • x - L₁.integralForm v x • v :=
      hfix _ hmem
    rw [map_sub, map_zsmul, map_zsmul, hgv] at hfix_x
    exact sub_left_inj.mp hfix_x
  ext x
  have hx := congrArg f₂ (hgid x)
  simpa [g] using hx

/-- Corollary of `isometry_eq_of_eq_on_ortho_of_pairing_one` for a primitive vector `v` in a
unimodular integral lattice `L₁` with `3 ≤ |L₁.integralForm v v|`. -/
theorem isometry_eq_of_eq_on_ortho_of_isPrimitive {V₂ : Type*} [AddCommGroup V₂] [Module ℚ V₂]
    {L₁ : IntegralLattice V} {L₂ : IntegralLattice V₂} (hUni : L₁.IsUnimodular) {v : L₁}
    (hv : IsPrimitiveLatticeVec L₁ v) (hnorm : 3 ≤ |L₁.integralForm v v|)
    (f₁ f₂ : L₁ ≃ₗ[ℤ] L₂)
    (hf₁ : ∀ x y : L₁, L₂.integralForm (f₁ x) (f₁ y) = L₁.integralForm x y)
    (hf₂ : ∀ x y : L₁, L₂.integralForm (f₂ x) (f₂ y) = L₁.integralForm x y)
    (hagree : ∀ y ∈ L₁.integralForm.primitiveSubmodule v, f₁ y = f₂ y) : f₁ = f₂ :=
  isometry_eq_of_eq_on_ortho_of_pairing_one ⟨hUni.nondegenerate⟩
    (exists_integralForm_eq_one_of_isPrimitive hUni hv) hnorm f₁ f₂ hf₁ hf₂ hagree

/-- Corollary for a primitive vector `v` in a unimodular integral lattice `L₁` with
`4 ≤ L₁.integralForm v v` (the first even norm above `2`). -/
theorem isometry_eq_of_eq_on_ortho_of_four_le_norm {V₂ : Type*} [AddCommGroup V₂] [Module ℚ V₂]
    {L₁ : IntegralLattice V} {L₂ : IntegralLattice V₂} (hUni : L₁.IsUnimodular) {v : L₁}
    (hv : IsPrimitiveLatticeVec L₁ v) (hnorm : 4 ≤ L₁.integralForm v v)
    (f₁ f₂ : L₁ ≃ₗ[ℤ] L₂)
    (hf₁ : ∀ x y : L₁, L₂.integralForm (f₁ x) (f₁ y) = L₁.integralForm x y)
    (hf₂ : ∀ x y : L₁, L₂.integralForm (f₂ x) (f₂ y) = L₁.integralForm x y)
    (hagree : ∀ y ∈ L₁.integralForm.primitiveSubmodule v, f₁ y = f₂ y) : f₁ = f₂ :=
  isometry_eq_of_eq_on_ortho_of_isPrimitive hUni hv
    (le_trans (by omega : (3 : ℤ) ≤ 4) (le_trans hnorm (le_abs_self _))) f₁ f₂ hf₁ hf₂ hagree

/-- **Sharpness at norm `2` on integral lattices.** For any integral lattice `L` and any vector
`v : L` of norm `L.integralForm v v = 2`, reflection in `v` yields a nontrivial `ℤ`-linear
isometry `f : L ≃ₗ[ℤ] L` fixing `v⊥` pointwise and sending `f v = -v`. -/
theorem exists_integralLattice_isometry_fixing_ortho_neg_self {L : IntegralLattice V} {v : L}
    (hv : L.integralForm v v = 2) :
    ∃ f : L ≃ₗ[ℤ] L,
      (∀ x y : L, L.integralForm (f x) (f y) = L.integralForm x y) ∧
      (∀ y ∈ L.integralForm.primitiveSubmodule v, f y = y) ∧
      f v = -v ∧ f ≠ LinearEquiv.refl ℤ L := by
  have hsym := L.isSymm_integralForm
  have hinv : Function.Involutive (fun x : L ↦ x - L.integralForm v x • v) := fun x ↦ by
    dsimp only
    have hc : L.integralForm v (x - L.integralForm v x • v) = -L.integralForm v x := by
      rw [map_sub, map_zsmul, smul_eq_mul, hv]; ring
    rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
  let f : L ≃ₗ[ℤ] L :=
    { toFun := fun x ↦ x - L.integralForm v x • v
      invFun := fun x ↦ x - L.integralForm v x • v
      left_inv := hinv
      right_inv := hinv
      map_add' := fun x y ↦ by rw [map_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [map_zsmul, RingHom.id_apply, smul_sub, smul_eq_mul, mul_smul] }
  have hf_isom : ∀ x y : L, L.integralForm (f x) (f y) = L.integralForm x y := fun x y ↦ by
    change L.integralForm (x - L.integralForm v x • v) (y - L.integralForm v y • v) = _
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym.eq x v, hv]
    ring
  have hf_fix : ∀ y ∈ L.integralForm.primitiveSubmodule v, f y = y := fun y hy ↦ by
    change y - L.integralForm v y • v = y
    rw [LinearMap.BilinForm.mem_primitiveSubmodule_iff.mp hy, zero_smul, sub_zero]
  have hf_self : f v = -v := by
    change v - L.integralForm v v • v = -v
    rw [hv, show (2 : ℤ) = 1 + 1 by decide, add_smul, one_smul]
    abel
  have hv_ne : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hf_ne : f ≠ LinearEquiv.refl ℤ L := by
    intro heq
    have h1 : f v = v := by rw [heq]; rfl
    rw [hf_self] at h1
    have h2 : (2 : ℤ) • v = 0 := by
      rw [show (2 : ℤ) = 1 + 1 by decide, add_smul, one_smul]
      exact eq_neg_iff_add_eq_zero.mp h1.symm
    exact hv_ne (eq_of_zsmul_eq_integralLattice' (by decide : (2 : ℤ) ≠ 0) (by simpa using h2))
  exact ⟨f, hf_isom, hf_fix, hf_self, hf_ne⟩

end UnimodularOrthogonalExtension

section SphericalMukaiSharpness

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Any Mukai vector `w` orthogonal to a spherical Mukai vector `v` is fixed by
`sphericalMukaiReflection B v hv`. -/
theorem sphericalMukaiReflection_eq_self_of_ortho (B : LinearMap.BilinForm R L) (v : R × L × R)
    (hv : IsSphericalMukaiVector B v) {w : R × L × R} (hw : mukaiBilinForm B v w = 0) :
    sphericalMukaiReflection B v hv w = w := by
  rw [sphericalMukaiReflection_apply, hw, zero_smul, sub_zero]

/-- Over an integral domain with `(2 : R) ≠ 0`, every spherical Mukai vector is nonzero and its
spherical Mukai reflection is distinct from the identity. -/
theorem sphericalMukaiReflection_ne_id [IsDomain R] [NeZero (2 : R)]
    (B : LinearMap.BilinForm R L) (v : R × L × R) (hv : IsSphericalMukaiVector B v) :
    v ≠ 0 ∧ sphericalMukaiReflection B v hv ≠ LinearEquiv.refl R (R × L × R) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hv_ne : v ≠ 0 := by
    rintro rfl
    have h0 : (0 : R) = 2 := by simpa [isSphericalMukaiVector_iff] using hv
    exact h2 h0.symm
  refine ⟨hv_ne, fun heq ↦ ?_⟩
  have hself : sphericalMukaiReflection B v hv v = v := by rw [heq]; rfl
  rw [sphericalMukaiReflection_self] at hself
  have h2v : (2 : R) • v = 0 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    exact eq_neg_iff_add_eq_zero.mp hself.symm
  have h2_smul_eq : (2 : R) * mukaiBilinForm B v v = 0 := by
    rw [← LinearMap.BilinForm.smul_left, h2v, LinearMap.BilinForm.zero_left]
  have hvv : mukaiBilinForm B v v = 2 := hv
  rw [hvv] at h2_smul_eq
  exact h2 (mul_self_eq_zero.mp h2_smul_eq)

end SphericalMukaiSharpness

/-! ### 2. Exponential Mukai shifts, diagonal twist, and canonical isometry factorization -/

section MukaiDiagonalTwist

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The **Mukai diagonal twist** `(r, l, s) ↦ (s, -l, r)` on `R × L × R`, swapping rank and
degree while negating the middle lattice component. -/
def mukaiDiagonalTwist : (R × L × R) ≃ₗ[R] (R × L × R) where
  toFun v := (v.2.2, -v.2.1, v.1)
  invFun v := (v.2.2, -v.2.1, v.1)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' v w := by ext <;> simp [add_comm]
  map_smul' c v := by ext <;> simp

/-- Definitional unfolding of `mukaiDiagonalTwist`. -/
theorem mukaiDiagonalTwist_def (v : R × L × R) :
    (mukaiDiagonalTwist v : R × L × R) = (v.2.2, -v.2.1, v.1) := rfl

@[simp, grind =] theorem mukaiDiagonalTwist_apply (v : R × L × R) :
    (mukaiDiagonalTwist v : R × L × R) = (v.2.2, -v.2.1, v.1) := rfl

@[simp, grind =] theorem mukaiDiagonalTwist_symm :
    (mukaiDiagonalTwist : (R × L × R) ≃ₗ[R] (R × L × R)).symm = mukaiDiagonalTwist := rfl

/-- The Mukai diagonal twist is an involution on `R × L × R`. -/
theorem mukaiDiagonalTwist_involutive :
    Function.Involutive (mukaiDiagonalTwist : (R × L × R) ≃ₗ[R] (R × L × R)) :=
  fun v ↦ by ext <;> simp

/-- The Mukai diagonal twist preserves `mukaiBilinForm B` for every bilinear form `B`. -/
theorem mukaiBilinForm_mukaiDiagonalTwist (B : LinearMap.BilinForm R L) (v w : R × L × R) :
    mukaiBilinForm B (mukaiDiagonalTwist v) (mukaiDiagonalTwist w) = mukaiBilinForm B v w := by
  simp only [mukaiBilinForm_apply, mukaiDiagonalTwist_apply, map_neg, LinearMap.neg_apply, neg_neg]
  ring

/-- The composition of `mukaiDiagonalTwist` with `mukaiDual` equals the spherical Mukai reflection
along the canonical spherical vector `(1, 0, -1)`. -/
theorem mukaiDiagonalTwist_mukaiDual_eq_sphericalReflection (B : LinearMap.BilinForm R L)
    (hv : IsSphericalMukaiVector B (1, 0, -1)) (w : R × L × R) :
    mukaiDiagonalTwist (mukaiDual w) = sphericalMukaiReflection B (1, 0, -1) hv w := by
  rw [sphericalMukaiReflection_apply, mukaiBilinForm_apply]
  ext <;> simp

end MukaiDiagonalTwist

section MukaiExpShiftBasic

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- The **exponential Mukai vector** $e^\gamma := (1, \gamma, B(\gamma, \gamma) / 2)$ in
`K × L × K`. -/
def mukaiExp (B : LinearMap.BilinForm K L) (γ : L) : K × L × K :=
  (1, γ, B γ γ / 2)

/-- Definitional unfolding of `mukaiExp`. -/
theorem mukaiExp_def (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiExp B γ = (1, γ, B γ γ / 2) := rfl

@[simp, grind =] theorem mukaiExp_fst (B : LinearMap.BilinForm K L) (γ : L) :
    (mukaiExp B γ).1 = 1 := rfl

@[simp, grind =] theorem mukaiExp_snd_fst (B : LinearMap.BilinForm K L) (γ : L) :
    (mukaiExp B γ).2.1 = γ := rfl

@[simp, grind =] theorem mukaiExp_snd_snd (B : LinearMap.BilinForm K L) (γ : L) :
    (mukaiExp B γ).2.2 = B γ γ / 2 := rfl

@[simp, grind =] theorem mukaiExp_zero (B : LinearMap.BilinForm K L) :
    mukaiExp B 0 = (1, 0, 0) := by simp [mukaiExp_def]

/-- The **exponential Mukai shift** $T_\gamma := T_{\gamma, B(\gamma,\gamma)/2}$ acting on
`K × L × K` by
$(r, l, s) \mapsto (r,\, l + r\gamma,\, s + B(\gamma, l) + r B(\gamma, \gamma)/2)$. -/
def mukaiExpShift (B : LinearMap.BilinForm K L) (γ : L) : (K × L × K) →ₗ[K] (K × L × K) :=
  mukaiExpTwist B γ (B γ γ / 2)

/-- Definitional unfolding of `mukaiExpShift`. -/
theorem mukaiExpShift_def (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiExpShift B γ = mukaiExpTwist B γ (B γ γ / 2) := rfl

@[simp, grind =] theorem mukaiExpShift_apply (B : LinearMap.BilinForm K L) (γ : L)
    (v : K × L × K) :
    mukaiExpShift B γ v =
      (v.1, v.2.1 + v.1 • γ, v.2.2 + B γ v.2.1 + v.1 * (B γ γ / 2)) := rfl

@[simp, grind =] theorem mukaiExpShift_zero (B : LinearMap.BilinForm K L) :
    mukaiExpShift B 0 = LinearMap.id := by
  rw [mukaiExpShift_def]
  simp

/-- `mukaiExpShift B γ` maps `(1, 0, 0)` to $e^\gamma$. -/
theorem mukaiExpShift_one_zero_zero (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiExpShift B γ (1, 0, 0) = mukaiExp B γ := by
  ext <;> simp [mukaiExp_def]

/-- `mukaiExpShift B γ` fixes the point class `(0, 0, 1)`. -/
theorem mukaiExpShift_zero_zero_one (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiExpShift B γ (0, 0, 1) = (0, 0, 1) := by
  ext <;> simp

/-- `mukaiDual` intertwines `mukaiExpShift B γ` with `mukaiExpShift B (-γ)`. -/
theorem mukaiDual_mukaiExpShift (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) :
    mukaiDual (mukaiExpShift B γ v) = mukaiExpShift B (-γ) (mukaiDual v) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [smul_neg, add_comm]
  · simp

/-- The **shifted slope vector** $\delta_\gamma(v) := r^{-1} l - \gamma$ of a Mukai vector
`v = (r, l, s)` relative to a $B$-field shift `γ`. -/
def mukaiDelta (γ : L) (v : K × L × K) : L :=
  v.1⁻¹ • v.2.1 - γ

/-- Definitional unfolding of `mukaiDelta`. -/
theorem mukaiDelta_def (γ : L) (v : K × L × K) : mukaiDelta γ v = v.1⁻¹ • v.2.1 - γ := rfl

@[simp, grind =] theorem mukaiDelta_apply (γ : L) (r : K) (l : L) (s : K) :
    mukaiDelta γ (r, l, s) = r⁻¹ • l - γ := rfl

/-- The **shifted degree** $s_\gamma(v) := s - B(l, \gamma) + r B(\gamma, \gamma)/2$ of a Mukai
vector `v = (r, l, s)` relative to `γ`. -/
def mukaiShiftedDegree (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) : K :=
  v.2.2 - B v.2.1 γ + v.1 * (B γ γ / 2)

/-- Definitional unfolding of `mukaiShiftedDegree`. -/
theorem mukaiShiftedDegree_def (B : LinearMap.BilinForm K L) (γ : L) (v : K × L × K) :
    mukaiShiftedDegree B γ v = v.2.2 - B v.2.1 γ + v.1 * (B γ γ / 2) := rfl

@[simp, grind =] theorem mukaiShiftedDegree_apply (B : LinearMap.BilinForm K L) (γ : L)
    (r : K) (l : L) (s : K) :
    mukaiShiftedDegree B γ (r, l, s) = s - B l γ + r * (B γ γ / 2) := rfl

/-- Pairing $e^\gamma$ with `v` equals minus the shifted degree $-s_\gamma(v)$ when `B` is
symmetric. -/
theorem mukaiBilinForm_mukaiExp_eq_neg_shiftedDegree {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ : L) (v : K × L × K) :
    mukaiBilinForm B (mukaiExp B γ) v = -mukaiShiftedDegree B γ v := by
  simp only [mukaiBilinForm_apply, mukaiExp_def, mukaiShiftedDegree_def, hB.eq γ v.2.1]
  ring

end MukaiExpShiftBasic

section MukaiExpShiftCharZero

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]

/-- Every exponential Mukai vector $e^\gamma$ has Mukai quadratic norm `0`. -/
theorem mukaiQuadNorm_mukaiExp (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiQuadNorm B (mukaiExp B γ) = 0 := by
  rw [mukaiQuadNorm_apply, mukaiExp_def]
  field_simp
  ring

/-- Every exponential Mukai vector $e^\gamma$ is Mukai isotropic. -/
theorem isMukaiIsotropic_mukaiExp (B : LinearMap.BilinForm K L) (γ : L) :
    IsMukaiIsotropic B (mukaiExp B γ) :=
  ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), mukaiQuadNorm_mukaiExp B γ⟩

/-- Exact Mukai pairing of two exponential vectors:
$\langle e^{\gamma_1}, e^{\gamma_2} \rangle = -\frac{1}{2} B(\gamma_1 - \gamma_2,
\gamma_1 - \gamma_2)$ when `B` is symmetric. -/
theorem mukaiBilinForm_mukaiExp_mukaiExp {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ₁ γ₂ : L) :
    mukaiBilinForm B (mukaiExp B γ₁) (mukaiExp B γ₂) = -(B (γ₁ - γ₂) (γ₁ - γ₂) / 2) := by
  simp only [mukaiBilinForm_apply, mukaiExp_def, map_sub, LinearMap.sub_apply, hB.eq γ₂ γ₁]
  field_simp
  ring

/-- Composition law $T_{\gamma_1} \circ T_{\gamma_2} = T_{\gamma_1 + \gamma_2}$ for
symmetric `B`. -/
theorem mukaiExpShift_comp {B : LinearMap.BilinForm K L} (hB : B.IsSymm) (γ₁ γ₂ : L) :
    (mukaiExpShift B γ₁).comp (mukaiExpShift B γ₂) = mukaiExpShift B (γ₁ + γ₂) := by
  rw [mukaiExpShift_def, mukaiExpShift_def, mukaiExpShift_def, mukaiExpTwist_comp]
  congr 1
  simp only [map_add, LinearMap.add_apply, hB.eq γ₂ γ₁]
  field_simp
  ring

/-- `mukaiExpShift B γ` as a `K`-linear equivalence with inverse `mukaiExpShift B (-γ)`. -/
def mukaiExpShiftEquiv (B : LinearMap.BilinForm K L) (γ : L) : (K × L × K) ≃ₗ[K] (K × L × K) :=
  mukaiExpTwistEquiv B γ (B γ γ / 2) (by field_simp)

/-- Definitional unfolding of `mukaiExpShiftEquiv`. -/
theorem mukaiExpShiftEquiv_def (B : LinearMap.BilinForm K L) (γ : L) :
    mukaiExpShiftEquiv B γ = mukaiExpTwistEquiv B γ (B γ γ / 2) (by field_simp) := rfl

@[simp, grind =] theorem mukaiExpShiftEquiv_apply (B : LinearMap.BilinForm K L) (γ : L)
    (v : K × L × K) : mukaiExpShiftEquiv B γ v = mukaiExpShift B γ v := rfl

@[simp, grind =] theorem mukaiExpShiftEquiv_symm_apply (B : LinearMap.BilinForm K L) (γ : L)
    (v : K × L × K) : (mukaiExpShiftEquiv B γ).symm v = mukaiExpShift B (-γ) v := by
  change mukaiExpTwist B (-γ) (B γ γ / 2) v = mukaiExpTwist B (-γ) (B (-γ) (-γ) / 2) v
  simp

/-- `mukaiExpShift B γ` bundled as an isometry equivalence of `mukaiBilinForm B` when `B` is
symmetric. -/
def mukaiExpShiftIsometryEquiv (B : LinearMap.BilinForm K L) (γ : L) (hB : B.IsSymm) :
    (mukaiBilinForm B).IsometryEquiv (mukaiBilinForm B) :=
  mukaiExpTwistIsometryEquiv B γ (B γ γ / 2) hB (by field_simp)

@[simp, grind =] theorem mukaiExpShiftIsometryEquiv_apply (B : LinearMap.BilinForm K L) (γ : L)
    (hB : B.IsSymm) (v : K × L × K) :
    mukaiExpShiftIsometryEquiv B γ hB v = mukaiExpShift B γ v := rfl

@[simp, grind =] theorem mukaiExpShiftIsometryEquiv_symm_apply (B : LinearMap.BilinForm K L)
    (γ : L) (hB : B.IsSymm) (v : K × L × K) :
    (mukaiExpShiftIsometryEquiv B γ hB).symm v = mukaiExpShift B (-γ) v := by
  change mukaiExpTwist B (-γ) (B γ γ / 2) v = mukaiExpTwist B (-γ) (B (-γ) (-γ) / 2) v
  simp

/-- `mukaiExpShift B γ` preserves `mukaiBilinForm B` when `B` is symmetric. -/
theorem mukaiBilinForm_mukaiExpShift {B : LinearMap.BilinForm K L} (hB : B.IsSymm) (γ : L)
    (v w : K × L × K) :
    mukaiBilinForm B (mukaiExpShift B γ v) (mukaiExpShift B γ w) = mukaiBilinForm B v w :=
  mukaiBilinForm_mukaiExpTwist hB (by field_simp) v w

/-- Exact shift decomposition of a Mukai vector `v` with `v.1 ≠ 0`:
$v = T_\gamma\bigl(r,\, r \cdot \delta_\gamma(v),\, s_\gamma(v)\bigr)$. -/
theorem mukaiExpShift_decomp {B : LinearMap.BilinForm K L} (hB : B.IsSymm) (γ : L)
    {v : K × L × K} (hr : v.1 ≠ 0) :
    mukaiExpShift B γ (v.1, v.1 • mukaiDelta γ v, mukaiShiftedDegree B γ v) = v := by
  have hmid : v.1 • mukaiDelta γ v + v.1 • γ = v.2.1 := by
    rw [mukaiDelta_def, smul_sub, ← mul_smul, mul_inv_cancel₀ hr, one_smul, sub_add_cancel]
  refine Prod.ext rfl (Prod.ext hmid ?_)
  simp only [mukaiExpShift_apply, mukaiShiftedDegree_def, mukaiDelta_def, map_smul, map_sub,
    smul_eq_mul, hB.eq γ v.2.1]
  field_simp [hr]
  ring

/-- Quadratic norm formula in shifted coordinates for `v.1 ≠ 0`:
$q_{\mathrm{Muk}, B}(v) = r^2 B(\delta_\gamma(v), \delta_\gamma(v)) - 2 r s_\gamma(v)$. -/
theorem mukaiQuadNorm_eq_delta_shiftedDegree {B : LinearMap.BilinForm K L} (hB : B.IsSymm)
    (γ : L) {v : K × L × K} (hr : v.1 ≠ 0) :
    mukaiQuadNorm B v =
      v.1 ^ 2 * B (mukaiDelta γ v) (mukaiDelta γ v) - 2 * v.1 * mukaiShiftedDegree B γ v := by
  have h1 := mukaiBilinForm_mukaiExpShift hB γ
    (v.1, v.1 • mukaiDelta γ v, mukaiShiftedDegree B γ v)
    (v.1, v.1 • mukaiDelta γ v, mukaiShiftedDegree B γ v)
  rw [mukaiExpShift_decomp hB γ hr] at h1
  rw [mukaiQuadNorm_def, h1, mukaiBilinForm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end MukaiExpShiftCharZero

section CanonicalDecomposition

variable {K L₁ L₂ : Type*} [Field K]
  [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]

private lemma canonical_decomp_mid_outer_zero {B₁ : LinearMap.BilinForm K L₁}
    {B₂ : LinearMap.BilinForm K L₂} {r₀ : K} (hr₀ : r₀ ≠ 0)
    (h : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hh1 : h (1, 0, 0) = (0, 0, r₀⁻¹)) (hh3 : h (0, 0, 1) = (r₀, 0, 0)) :
    (∀ η : L₁, (h (0, η, 0)).1 = 0 ∧ (h (0, η, 0)).2.2 = 0) ∧
      (∀ η' : L₂, (h.symm (0, η', 0)).1 = 0 ∧ (h.symm (0, η', 0)).2.2 = 0) := by
  refine ⟨fun η ↦ ⟨?_, ?_⟩, fun η' ↦ ⟨?_, ?_⟩⟩
  · have hp := h.map_app (0, η, 0) (1, 0, 0)
    rw [hh1] at hp
    simp only [mukaiBilinForm_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      sub_zero, zero_sub, neg_eq_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_right (inv_ne_zero hr₀)
  · have hp := h.map_app (0, η, 0) (0, 0, 1)
    rw [hh3] at hp
    simp only [mukaiBilinForm_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      sub_zero, zero_sub, neg_eq_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left hr₀
  · have hp := h.symm.map_app (0, η', 0) (r₀, 0, 0)
    have hback : h.symm (r₀, 0, 0) = (0, 0, 1) := by rw [← hh3, h.symm_apply_apply]
    rw [hback] at hp
    simpa only [mukaiBilinForm_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      sub_zero, mul_one, zero_sub, neg_eq_zero] using hp
  · have hp := h.symm.map_app (0, η', 0) (0, 0, r₀⁻¹)
    have hback : h.symm (0, 0, r₀⁻¹) = (1, 0, 0) := by rw [← hh1, h.symm_apply_apply]
    rw [hback] at hp
    simpa only [mukaiBilinForm_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      sub_zero, one_mul, zero_sub, neg_eq_zero] using hp

private def canonicalDecompMidIso {B₁ : LinearMap.BilinForm K L₁}
    {B₂ : LinearMap.BilinForm K L₂} {r₀ : K} (hr₀ : r₀ ≠ 0)
    (h : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hh1 : h (1, 0, 0) = (0, 0, r₀⁻¹)) (hh3 : h (0, 0, 1) = (r₀, 0, 0)) :
    B₁.IsometryEquiv B₂ :=
  let hzero := canonical_decomp_mid_outer_zero hr₀ h hh1 hh3
  { toFun := fun η ↦ -(h (0, η, 0)).2.1
    invFun := fun η' ↦ -(h.symm (0, η', 0)).2.1
    map_add' := fun η₁ η₂ ↦ by
      have hadd : ((0, η₁ + η₂, 0) : K × L₁ × K) = (0, η₁, 0) + (0, η₂, 0) := by ext <;> simp
      rw [hadd, map_add]; simp [add_comm]
    map_smul' := fun c η ↦ by
      have hsm : ((0, c • η, 0) : K × L₁ × K) = c • ((0, η, 0) : K × L₁ × K) := by ext <;> simp
      rw [hsm, map_smul]; simp [smul_neg]
    left_inv := fun η ↦ by
      dsimp only
      have heq : ((0, -(h (0, η, 0)).2.1, 0) : K × L₂ × K) = -h (0, η, 0) := by
        ext <;> simp [(hzero.1 η).1, (hzero.1 η).2]
      rw [heq, map_neg, h.symm_apply_apply]; simp
    right_inv := fun η' ↦ by
      dsimp only
      have heq : ((0, -(h.symm (0, η', 0)).2.1, 0) : K × L₁ × K) = -h.symm (0, η', 0) := by
        ext <;> simp [(hzero.2 η').1, (hzero.2 η').2]
      rw [heq, map_neg, h.apply_symm_apply]; simp
    map_app' := fun η₁ η₂ ↦ by
      have hp := h.map_app (0, η₂, 0) (0, η₁, 0)
      simp only [mukaiBilinForm_apply, (hzero.1 _).1, (hzero.1 _).2, mul_zero, sub_zero] at hp
      simpa [map_neg, LinearMap.neg_apply] using hp }

private lemma canonical_decomp_apply {B₁ : LinearMap.BilinForm K L₁}
    {B₂ : LinearMap.BilinForm K L₂} {r₀ : K} (hr₀ : r₀ ≠ 0)
    (h : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hh1 : h (1, 0, 0) = (0, 0, r₀⁻¹)) (hh3 : h (0, 0, 1) = (r₀, 0, 0))
    (x : K) (η : L₁) (y : K) :
    h (x, η, y) = (y * r₀, -(canonicalDecompMidIso hr₀ h hh1 hh3 η), x / r₀) := by
  have hzero := (canonical_decomp_mid_outer_zero hr₀ h hh1 hh3).1 η
  have hsplit : (x, η, y) = x • (1, 0, 0) + (0, η, 0) + y • (0, 0, 1) := by ext <;> simp
  have hmid_eq : h (0, η, 0) = (0, -(canonicalDecompMidIso hr₀ h hh1 hh3 η), 0) := by
    refine Prod.ext hzero.1 (Prod.ext ?_ hzero.2)
    exact (neg_neg (h (0, η, 0)).2.1).symm
  rw [hsplit, map_add, map_add, map_smul, map_smul, hh1, hh3, hmid_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add,
      add_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, div_eq_mul_inv]

/-- **Canonical factorization of Mukai isometries.** Let `B₁` and `B₂` be symmetric bilinear forms
over a characteristic-zero field `K`, and let
`f : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂)` send a nonzero scalar multiple
`r₀ • mukaiExp B₁ γ` to the point class `(0, 0, 1)`. Then there exist unique `γ' : L₂` and
`isoL : B₁.IsometryEquiv B₂` such that for all `(x, η, y) : K × L₁ × K`,
`f (mukaiExpShift B₁ γ (x, η, y)) = mukaiExpShift B₂ γ' (y * r₀, -(isoL η), x / r₀)`. -/
theorem mukaiIsometry_canonical_decomposition [CharZero K] {B₁ : LinearMap.BilinForm K L₁}
    {B₂ : LinearMap.BilinForm K L₂} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    {r₀ : K} (hr₀ : r₀ ≠ 0) (γ : L₁)
    (f : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hf : f (r₀ • mukaiExp B₁ γ) = (0, 0, 1)) :
    ∃! p : L₂ × B₁.IsometryEquiv B₂,
      ∀ (x : K) (η : L₁) (y : K),
        f (mukaiExpShift B₁ γ (x, η, y)) =
          mukaiExpShift B₂ p.1 (y * r₀, -(p.2 η), x / r₀) := by
  let g : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂) :=
    (mukaiExpShiftIsometryEquiv B₁ γ hB₁).trans f
  have hg1 : g (1, 0, 0) = (0, 0, r₀⁻¹) := by
    have hsmul : r₀ • g (1, 0, 0) = (0, 0, 1) := by
      change r₀ • f (mukaiExpShift B₁ γ (1, 0, 0)) = (0, 0, 1)
      rw [mukaiExpShift_one_zero_zero, ← map_smul, hf]
    have hinv := congrArg (fun z : K × L₂ × K ↦ r₀⁻¹ • z) hsmul
    simpa [smul_smul, inv_mul_cancel₀ hr₀] using hinv
  have hpt : (g (0, 0, 1)).1 = r₀ := by
    have hp := g.map_app (0, 0, 1) (1, 0, 0)
    rw [hg1] at hp
    simp only [mukaiBilinForm_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      sub_zero, one_mul, zero_sub, neg_inj] at hp
    calc (g (0, 0, 1)).1 = ((g (0, 0, 1)).1 * r₀⁻¹) * r₀ := by field_simp [hr₀]
      _ = r₀ := by rw [hp, one_mul]
  let γ' : L₂ := r₀⁻¹ • (g (0, 0, 1)).2.1
  have hpt_eq : g (0, 0, 1) = mukaiExpShift B₂ γ' (r₀, 0, 0) := by
    have hmid : (g (0, 0, 1)).2.1 = r₀ • γ' := by simp [γ', smul_smul, mul_inv_cancel₀ hr₀]
    have hpt_norm : mukaiQuadNorm B₂ (g (0, 0, 1)) = 0 := by
      rw [mukaiQuadNorm_def, g.map_app]; simp
    have hsnd : (g (0, 0, 1)).2.2 = r₀ * (B₂ γ' γ' / 2) := by
      rw [mukaiQuadNorm_apply, hpt, hmid] at hpt_norm
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hpt_norm
      have hsq : 2 * r₀ * (g (0, 0, 1)).2.2 = 2 * r₀ * (r₀ * (B₂ γ' γ' / 2)) := by
        have h0 : r₀ * (r₀ * B₂ γ' γ') = 2 * (r₀ * (g (0, 0, 1)).2.2) := sub_eq_zero.mp hpt_norm
        have h1 : 2 * (r₀ * (B₂ γ' γ' / 2)) = r₀ * B₂ γ' γ' := by field_simp
        linear_combination -h0 - r₀ * h1
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hr₀) hsq
    refine Prod.ext (by simp [hpt]) (Prod.ext (by simp [hmid]) (by simp [hsnd]))
  let h : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂) :=
    g.trans (mukaiExpShiftIsometryEquiv B₂ γ' hB₂).symm
  have hh_def : ∀ w : K × L₁ × K, h w = mukaiExpShift B₂ (-γ') (g w) := fun w ↦ by
    change (mukaiExpShiftIsometryEquiv B₂ γ' hB₂).symm (g w) = _
    rw [mukaiExpShiftIsometryEquiv_symm_apply]
  have hh1 : h (1, 0, 0) = (0, 0, r₀⁻¹) := by rw [hh_def, hg1]; ext <;> simp
  have hh3 : h (0, 0, 1) = (r₀, 0, 0) := by
    change (mukaiExpShiftIsometryEquiv B₂ γ' hB₂).symm (g (0, 0, 1)) = (r₀, 0, 0)
    rw [hpt_eq]; exact (mukaiExpShiftIsometryEquiv B₂ γ' hB₂).symm_apply_apply (r₀, 0, 0)
  let isoL : B₁.IsometryEquiv B₂ := canonicalDecompMidIso hr₀ h hh1 hh3
  have hf_eq : ∀ (x : K) (η : L₁) (y : K),
      f (mukaiExpShift B₁ γ (x, η, y)) = mukaiExpShift B₂ γ' (y * r₀, -(isoL η), x / r₀) := by
    intro x η y
    have h1 : h (x, η, y) = mukaiExpShift B₂ (-γ') (f (mukaiExpShift B₁ γ (x, η, y))) :=
      hh_def (x, η, y)
    rw [← canonical_decomp_apply hr₀ h hh1 hh3 x η y, h1, ← LinearMap.comp_apply,
      mukaiExpShift_comp hB₂ γ' (-γ'), add_neg_cancel, mukaiExpShift_zero, LinearMap.id_apply]
  refine ⟨(γ', isoL), hf_eq, fun ⟨γ₂, iso₂⟩ hEq ↦ ?_⟩
  have hγ : γ₂ = γ' := by
    have h001 := (hf_eq 0 0 1).symm.trans (hEq 0 0 1)
    have hmid := congrArg (fun z : K × L₂ × K ↦ z.2.1) h001
    simp only [mukaiExpShift_apply, map_zero, neg_zero, one_mul, zero_add] at hmid
    exact smul_right_injective L₂ hr₀ hmid.symm
  have hiso : iso₂ = isoL := by
    apply DFunLike.ext
    intro η
    have hη := (hf_eq 0 η 0).symm.trans (hEq 0 η 0)
    rw [hγ] at hη
    have hmid := congrArg (fun z : K × L₂ × K ↦ z.2.1) hη
    simp only [mukaiExpShift_apply, zero_mul, zero_smul, add_zero] at hmid
    exact neg_injective hmid.symm
  exact Prod.ext hγ hiso

end CanonicalDecomposition

/-! ### 3. Integral Mukai twist normalization for point-class-fixing isometries -/

section IntegralMukaiTwistNormalization

variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]

/-- Any Mukai isometry fixing both the point class `(0, 0, 1)` and the structure-sheaf Mukai
vector `(1, 0, 1)` fixes `(1, 0, 0)` and restricts uniquely to a bilinear-form isometry
`φ : B₁.IsometryEquiv B₂` acting block-diagonally as `(r, x, s) ↦ (r, φ x, s)`. -/
theorem mukaiIsometry_restrict_of_fixes_point_and_structSheaf
    {B₁ : LinearMap.BilinForm R L₁} {B₂ : LinearMap.BilinForm R L₂}
    (g : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hpt : g (0, 0, 1) = (0, 0, 1)) (hO : g (1, 0, 1) = (1, 0, 1)) :
    ∃! φ : B₁.IsometryEquiv B₂, ∀ (r : R) (x : L₁) (s : R), g (r, x, s) = (r, φ x, s) := by
  have h100 : g (1, 0, 0) = (1, 0, 0) := by
    have hsub : ((1 : R), (0 : L₁), (0 : R)) = (1, 0, 1) - (0, 0, 1) := by ext <;> simp
    rw [hsub, map_sub, hO, hpt]
    ext <;> simp
  have hpt_symm : g.symm (0, 0, 1) = (0, 0, 1) := by
    rw [← hpt, g.symm_apply_apply]
  have h100_symm : g.symm (1, 0, 0) = (1, 0, 0) := by
    rw [← h100, g.symm_apply_apply]
  have hg_mid : ∀ x : L₁, (g (0, x, 0)).1 = 0 ∧ (g (0, x, 0)).2.2 = 0 := fun x ↦ by
    have h1 : mukaiBilinForm B₂ (g (0, x, 0)) (0, 0, 1) = 0 := by
      rw [← hpt, g.map_app]; simp [mukaiBilinForm_apply]
    have h2 : mukaiBilinForm B₂ (g (0, x, 0)) (1, 0, 0) = 0 := by
      rw [← h100, g.map_app]; simp [mukaiBilinForm_apply]
    simp only [mukaiBilinForm_apply, map_zero, mul_one, one_mul, mul_zero,
      zero_mul, zero_sub, sub_zero, neg_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hgs_mid : ∀ y : L₂, (g.symm (0, y, 0)).1 = 0 ∧ (g.symm (0, y, 0)).2.2 = 0 := fun y ↦ by
    have h1 : mukaiBilinForm B₁ (g.symm (0, y, 0)) (0, 0, 1) = 0 := by
      rw [← hpt_symm, g.symm.map_app]; simp [mukaiBilinForm_apply]
    have h2 : mukaiBilinForm B₁ (g.symm (0, y, 0)) (1, 0, 0) = 0 := by
      rw [← h100_symm, g.symm.map_app]; simp [mukaiBilinForm_apply]
    simp only [mukaiBilinForm_apply, map_zero, mul_one, one_mul, mul_zero,
      zero_mul, zero_sub, sub_zero, neg_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hg_eq : ∀ x : L₁, g (0, x, 0) = (0, (g (0, x, 0)).2.1, 0) := fun x ↦
    Prod.ext (hg_mid x).1 (Prod.ext rfl (hg_mid x).2)
  have hgs_eq : ∀ y : L₂, g.symm (0, y, 0) = (0, (g.symm (0, y, 0)).2.1, 0) := fun y ↦
    Prod.ext (hgs_mid y).1 (Prod.ext rfl (hgs_mid y).2)
  let φ : B₁.IsometryEquiv B₂ :=
    { toFun := fun x ↦ (g (0, x, 0)).2.1
      invFun := fun y ↦ (g.symm (0, y, 0)).2.1
      map_add' := fun x₁ x₂ ↦ by
        have h : ((0 : R), x₁ + x₂, (0 : R)) = (0, x₁, 0) + (0, x₂, 0) := by ext <;> simp
        rw [h, map_add]; rfl
      map_smul' := fun c x ↦ by
        have h : ((0 : R), c • x, (0 : R)) = c • ((0 : R), x, (0 : R)) := by ext <;> simp
        rw [h, map_smul]; rfl
      left_inv := fun x ↦ by
        have h := congrArg (fun z : R × L₁ × R ↦ z.2.1) (g.symm_apply_apply (0, x, 0))
        rw [hg_eq x] at h
        exact h
      right_inv := fun y ↦ by
        have h := congrArg (fun z : R × L₂ × R ↦ z.2.1) (g.apply_symm_apply (0, y, 0))
        rw [hgs_eq y] at h
        exact h
      map_app' := fun x₁ x₂ ↦ by
        have h := g.map_app (0, x₂, 0) (0, x₁, 0)
        rw [hg_eq x₁, hg_eq x₂] at h
        simpa [mukaiBilinForm_apply] using h }
  refine ⟨φ, fun r x s ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · have hdecomp : (r, x, s) = r • ((1 : R), (0 : L₁), (0 : R)) + (0, x, 0) +
        s • ((0 : R), (0 : L₁), (1 : R)) := by ext <;> simp
    rw [hdecomp, map_add, map_add, map_smul, map_smul, h100, hpt, hg_eq x]
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add,
      add_zero]
    rfl
  · apply DFunLike.ext
    intro x
    exact congrArg (fun z : R × L₂ × R ↦ z.2.1) (hφ' 0 x 0).symm

/-- **Integral Mukai twist factorization.** Let `f : (mukaiBilinForm B₁).IsometryEquiv
(mukaiBilinForm B₂)` fix the point class `(0, 0, 1)`, where `B₂` is symmetric. Setting
`d := (f (1, 0, 1)).2.1` and `k := (f (1, 0, 1)).2.2 - 1`, we have `B₂ d d = 2 * k`, and `f`
factors uniquely as `f (r, x, s) = mukaiExpTwist B₂ d k (r, φ x, s)` for a bilinear-form isometry
`φ : B₁.IsometryEquiv B₂`. Equivalently, untwisting by `mukaiExpTwist B₂ (-d) k` conjugates `f` to
a block-diagonal isometry `(r, x, s) ↦ (r, φ x, s)` fixing both `(0, 0, 1)` and `(1, 0, 1)`. -/
theorem mukaiIsometry_twist_factorization_of_fixes_point
    {B₁ : LinearMap.BilinForm R L₁} {B₂ : LinearMap.BilinForm R L₂}
    (hB₂ : B₂.IsSymm) (f : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂))
    (hpt : f (0, 0, 1) = (0, 0, 1)) :
    let d : L₂ := (f (1, 0, 1)).2.1
    let k : R := (f (1, 0, 1)).2.2 - 1
    B₂ d d = 2 * k ∧
      ∃! φ : B₁.IsometryEquiv B₂,
        ∀ (r : R) (x : L₁) (s : R), f (r, x, s) = mukaiExpTwist B₂ d k (r, φ x, s) := by
  intro d k
  have hf1 : (f (1, 0, 1)).1 = 1 := by
    have hpair := f.map_app (1, 0, 1) (0, 0, 1)
    rw [hpt] at hpair
    simp only [mukaiBilinForm_apply, map_zero, LinearMap.zero_apply, mul_one, zero_mul,
      zero_sub, sub_zero] at hpair
    exact neg_injective hpair
  have hdd : B₂ d d = 2 * k := by
    have hq := f.map_app (1, 0, 1) (1, 0, 1)
    simp only [mukaiBilinForm_apply, hf1, map_zero, one_mul, mul_one, zero_sub] at hq
    dsimp only [d, k]
    linear_combination hq
  have hdd_neg : B₂ (-d) (-d) = 2 * k := by
    rw [LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg, hdd]
  let twNeg := mukaiExpTwistIsometryEquiv B₂ (-d) k hB₂ hdd_neg
  let g : (mukaiBilinForm B₁).IsometryEquiv (mukaiBilinForm B₂) := f.trans twNeg
  have hg_pt : g (0, 0, 1) = (0, 0, 1) := by
    change mukaiExpTwist B₂ (-d) k (f (0, 0, 1)) = (0, 0, 1)
    rw [hpt]; ext <;> simp [mukaiExpTwist_apply]
  have hg_O : g (1, 0, 1) = (1, 0, 1) := by
    change mukaiExpTwist B₂ (-d) k (f (1, 0, 1)) = (1, 0, 1)
    have hfO : f (1, 0, 1) = (1, d, k + 1) := by
      refine Prod.ext hf1 (Prod.ext rfl ?_)
      dsimp only [k]; ring
    rw [hfO, mukaiExpTwist_apply]
    refine Prod.ext rfl (Prod.ext (by simp) ?_)
    rw [LinearMap.BilinForm.neg_left, hdd]
    ring
  obtain ⟨φ, hφ, hφ_uniq⟩ := mukaiIsometry_restrict_of_fixes_point_and_structSheaf g hg_pt hg_O
  refine ⟨hdd, φ, fun r x s ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · have hg_val : mukaiExpTwist B₂ (-d) k (f (r, x, s)) = (r, φ x, s) := hφ r x s
    have hcomp := congrArg (mukaiExpTwist B₂ d k) hg_val
    have hid : mukaiExpTwist B₂ d k (mukaiExpTwist B₂ (-d) k (f (r, x, s))) = f (r, x, s) := by
      change ((mukaiExpTwist B₂ d k).comp (mukaiExpTwist B₂ (-d) k)) (f (r, x, s)) = f (r, x, s)
      rw [mukaiExpTwist_comp_neg_right B₂ hdd]; rfl
    exact hid.symm.trans hcomp
  · apply hφ_uniq
    intro r x s
    change mukaiExpTwist B₂ (-d) k (f (r, x, s)) = (r, φ' x, s)
    rw [hφ' r x s]
    change ((mukaiExpTwist B₂ (-d) k).comp (mukaiExpTwist B₂ d k)) (r, φ' x, s) = (r, φ' x, s)
    rw [mukaiExpTwist_comp_neg_left B₂ hdd]; rfl

end IntegralMukaiTwistNormalization

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Non-vacuity witness on `mukaiLattice`: the Mukai vector `v = (1, 0, -2)` of norm `4` is
primitive in `mukaiLattice`. -/
theorem isPrimitiveLatticeVec_mukaiLattice_norm_four :
    IsPrimitiveLatticeVec mukaiLattice (mukaiCarrierEquivMukaiLattice (1, 0, -2)) ∧
      mukaiLattice.integralForm (mukaiCarrierEquivMukaiLattice (1, 0, -2))
        (mukaiCarrierEquivMukaiLattice (1, 0, -2)) = 4 := by
  refine ⟨⟨fun h0 ↦ ?_, fun n w hnw ↦ ?_⟩, ?_⟩
  · have h1 := congrArg (fun z ↦ (mukaiCarrierEquivMukaiLattice.symm z).1) h0
    simp at h1
  · have h1 := congrArg (fun z ↦ (mukaiCarrierEquivMukaiLattice.symm z).1) hnw
    simp only [map_zsmul, LinearEquiv.symm_apply_apply, Prod.smul_fst, smul_eq_mul] at h1
    exact isUnit_iff_exists_inv.mpr ⟨(mukaiCarrierEquivMukaiLattice.symm w).1, h1⟩
  · rw [integralForm_mukaiCarrierEquivMukaiLattice]
    simp

/-- Active uniqueness witness on `mukaiLattice`: any two isometries of `mukaiLattice` agreeing on
`(1, 0, -2)⊥` (norm `4`) are equal on all of `mukaiLattice`. -/
theorem isometry_eq_of_eq_on_ortho_mukaiLattice_norm_four (f₁ f₂ : mukaiLattice ≃ₗ[ℤ] mukaiLattice)
    (hf₁ : ∀ x y : mukaiLattice,
      mukaiLattice.integralForm (f₁ x) (f₁ y) = mukaiLattice.integralForm x y)
    (hf₂ : ∀ x y : mukaiLattice,
      mukaiLattice.integralForm (f₂ x) (f₂ y) = mukaiLattice.integralForm x y)
    (hagree : ∀ y ∈ mukaiLattice.integralForm.primitiveSubmodule
      (mukaiCarrierEquivMukaiLattice (1, 0, -2)), f₁ y = f₂ y) : f₁ = f₂ :=
  isometry_eq_of_eq_on_ortho_of_four_le_norm isUnimodular_mukaiLattice
    isPrimitiveLatticeVec_mukaiLattice_norm_four.1
    (le_of_eq isPrimitiveLatticeVec_mukaiLattice_norm_four.2.symm) f₁ f₂ hf₁ hf₂ hagree

/-- Sharpness witness on `mukaiLattice`: for the norm-`2` spherical vector `(1, 0, -1)`, there
exists a nontrivial isometry of `mukaiLattice` fixing `(1, 0, -1)⊥` pointwise and negating
`(1, 0, -1)`. -/
theorem exists_mukaiLattice_isometry_fixing_ortho_neg_self_norm_two :
    ∃ f : mukaiLattice ≃ₗ[ℤ] mukaiLattice,
      (∀ x y : mukaiLattice,
        mukaiLattice.integralForm (f x) (f y) = mukaiLattice.integralForm x y) ∧
      (∀ y ∈ mukaiLattice.integralForm.primitiveSubmodule
        (mukaiCarrierEquivMukaiLattice (1, 0, -1)), f y = y) ∧
      f (mukaiCarrierEquivMukaiLattice (1, 0, -1)) = -(mukaiCarrierEquivMukaiLattice (1, 0, -1)) ∧
      f ≠ LinearEquiv.refl ℤ mukaiLattice :=
  exists_integralLattice_isometry_fixing_ortho_neg_self (by
    rw [integralForm_mukaiCarrierEquivMukaiLattice]; simp)

end Witnesses

end AlgebraicGeometry
