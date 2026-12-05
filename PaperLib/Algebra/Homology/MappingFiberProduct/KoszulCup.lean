module

public import PaperLib.Algebra.Homology.MappingFiberProduct.CupProduct
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Koszul Complexes and Explicit Degree-(1, 1) and Degree-(1, 2) Cup Products

Reusable 2-variable and 3-variable (`c`-twisted) Koszul complexes and explicit cochain-level
cup products descending to cohomology (`KoszulComplex`).

## Main declarations

* **2-variable Koszul complex and cup product** (`KoszulComplex`): `koszul2D0`, `koszul2D1`,
  `koszul2_d1_comp_d0`, `koszul2Cup11`, `koszul2Cup11_d0_left`, `koszul2Cup11_d0_right`,
  `koszul2Cup11Cohomology`.
* **3-variable Koszul complex and mapping-fiber identification** (`KoszulComplex`): `koszul3D0`,
  `koszul3D1`, `koszul3D2`, `koszul3_d1_comp_d0`, `koszul3_d2_comp_d1`, `koszul3Deg1Equiv`,
  `koszul3Deg2Equiv`, `koszul3_mf_d0`, `koszul3_mf_d1`, `koszul3_mf_d2`.
* **Twisted 3-variable Koszul complex and `(1, 2) → 3` cup product** (`KoszulComplex`):
  `twistedKoszul3D0`, `twistedKoszul3D1`, `twistedKoszul3D2`, `twistedKoszul3D1_one`,
  `twistedKoszul3_d1_comp_d0`, `twistedKoszul3_d2_comp_d1`, `twistedKoszul3Cup12`,
  `twistedKoszul3Cup12_d0_left`, `twistedKoszul3Cup12_d1_right`, `twistedKoszul3Cup12Cohomology`.
-/

@[expose] public section

/-! ### 3. 2-Variable and 3-Variable (Twisted) Koszul Complexes and Explicit Cup Products -/

namespace KoszulComplex

section Koszul2
variable {R : Type*} [CommRing R]

section Ops2
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Degree `0 → 1` differential `x ↦ (u x, v x)` of the 2-variable Koszul complex. -/
def koszul2D0 (u v : M →ₗ[R] M) : M →ₗ[R] M × M := u.prod v

/-- Degree `1 → 2` differential `(x, y) ↦ v x - u y` of the 2-variable Koszul complex. -/
def koszul2D1 (u v : M →ₗ[R] M) : M × M →ₗ[R] M :=
  v.comp (LinearMap.fst R M M) - u.comp (LinearMap.snd R M M)

@[simp] theorem koszul2D0_apply (u v : M →ₗ[R] M) (x : M) : koszul2D0 u v x = (u x, v x) := rfl

@[simp] theorem koszul2D1_apply (u v : M →ₗ[R] M) (xy : M × M) :
    koszul2D1 u v xy = v xy.1 - u xy.2 := rfl

/-- Complex identity `d¹ ∘ d⁰ = 0` for the 2-variable Koszul complex of commuting `u, v`. -/
theorem koszul2_d1_comp_d0 {u v : M →ₗ[R] M} (huv : u.comp v = v.comp u) (x : M) :
    koszul2D1 u v (koszul2D0 u v x) = 0 := by
  have h : u (v x) = v (u x) := LinearMap.congr_fun huv x; simp [h]
end Ops2

section Cup2
variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
variable [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Explicit Herr--Benois degree `(1, 1) → 2` cup product on 2-variable Koszul complexes:
`(x₁, y₁) ∪ (x₂, y₂) = B x₁ (φ₂ y₂) - B y₁ (γ₂ x₂)`. -/
def koszul2Cup11 (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (φ₂ γ₂ : M₂ →ₗ[R] M₂) :
    (M₁ × M₁) →ₗ[R] (M₂ × M₂) →ₗ[R] M₃ :=
  LinearMap.mk₂ R
    (fun xy₁ xy₂ ↦ B xy₁.1 (φ₂ xy₂.2) - B xy₁.2 (γ₂ xy₂.1))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub])

@[simp] theorem koszul2Cup11_apply (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (φ₂ γ₂ : M₂ →ₗ[R] M₂)
    (xy₁ : M₁ × M₁) (xy₂ : M₂ × M₂) :
    koszul2Cup11 B φ₂ γ₂ xy₁ xy₂ = B xy₁.1 (φ₂ xy₂.2) - B xy₁.2 (γ₂ xy₂.1) := rfl

section Cup2Proofs
variable (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
variable {φ₁ γ₁ : M₁ →ₗ[R] M₁} {φ₂ γ₂ : M₂ →ₗ[R] M₂} {φ₃ γ₃ : M₃ →ₗ[R] M₃}

/-- Left coboundary vanishing modulo `im d¹`: pairing `d⁰ z` with a 1-cocycle `(x₂, y₂)` gives
`d¹ (-B z x₂, -B z y₂)`. -/
theorem koszul2Cup11_d0_left (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y))
    (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y)) (z : M₁) {xy₂ : M₂ × M₂}
    (hxy₂ : koszul2D1 (φ₂ - 1) (γ₂ - 1) xy₂ = 0) :
    koszul2Cup11 B φ₂ γ₂ (koszul2D0 (φ₁ - 1) (γ₁ - 1) z) xy₂ =
      koszul2D1 (φ₃ - 1) (γ₃ - 1) (-(B z xy₂.1), -(B z xy₂.2)) := by
  have hcoc : φ₂ xy₂.2 - γ₂ xy₂.1 = xy₂.2 - xy₂.1 := by
    simp only [koszul2D1_apply, LinearMap.sub_apply, one_apply_eq_self] at hxy₂
    calc φ₂ xy₂.2 - γ₂ xy₂.1
      _ = -(γ₂ xy₂.1 - xy₂.1 - (φ₂ xy₂.2 - xy₂.2)) + (xy₂.2 - xy₂.1) := by abel
      _ = xy₂.2 - xy₂.1 := by rw [hxy₂, neg_zero, zero_add]
  have hB : B z (φ₂ xy₂.2) - B z (γ₂ xy₂.1) = B z xy₂.2 - B z xy₂.1 := by
    rw [← map_sub, hcoc, map_sub]
  simp only [koszul2Cup11_apply, koszul2D0_apply, koszul2D1_apply, LinearMap.sub_apply,
    one_apply_eq_self, map_sub, map_neg, hφ, hγ]
  calc _ = φ₃ (B z xy₂.2) - γ₃ (B z xy₂.1) - (B z (φ₂ xy₂.2) - B z (γ₂ xy₂.1)) := by abel
    _ = φ₃ (B z xy₂.2) - γ₃ (B z xy₂.1) - (B z xy₂.2 - B z xy₂.1) := by rw [hB]
    _ = _ := by abel

/-- Right coboundary vanishing modulo `im d¹`: pairing a 1-cocycle `(x₁, y₁)` with `d⁰ w` gives
`d¹ (B x₁ (φ₂ w), B y₁ (γ₂ w))`. -/
theorem koszul2Cup11_d0_right (hcomm₂ : φ₂.comp γ₂ = γ₂.comp φ₂)
    (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y)) (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y))
    {xy₁ : M₁ × M₁} (hxy₁ : koszul2D1 (φ₁ - 1) (γ₁ - 1) xy₁ = 0) (w : M₂) :
    koszul2Cup11 B φ₂ γ₂ xy₁ (koszul2D0 (φ₂ - 1) (γ₂ - 1) w) =
      koszul2D1 (φ₃ - 1) (γ₃ - 1) (B xy₁.1 (φ₂ w), B xy₁.2 (γ₂ w)) := by
  have hcoc : γ₁ xy₁.1 - φ₁ xy₁.2 = xy₁.1 - xy₁.2 := by
    simp only [koszul2D1_apply, LinearMap.sub_apply, one_apply_eq_self] at hxy₁
    calc γ₁ xy₁.1 - φ₁ xy₁.2 = (γ₁ xy₁.1 - xy₁.1 - (φ₁ xy₁.2 - xy₁.2)) + (xy₁.1 - xy₁.2) := by abel
      _ = xy₁.1 - xy₁.2 := by rw [hxy₁, zero_add]
  have hφγw : φ₂ (γ₂ w) = γ₂ (φ₂ w) := LinearMap.congr_fun hcomm₂ w
  simp only [koszul2Cup11_apply, koszul2D0_apply, koszul2D1_apply, LinearMap.sub_apply,
    one_apply_eq_self, map_sub]
  rw [← hγ xy₁.1 (φ₂ w), ← hφ xy₁.2 (γ₂ w), ← hφγw]
  have hB : B (γ₁ xy₁.1) (φ₂ (γ₂ w)) - B (φ₁ xy₁.2) (φ₂ (γ₂ w)) =
      B xy₁.1 (φ₂ (γ₂ w)) - B xy₁.2 (φ₂ (γ₂ w)) := by
    rw [← LinearMap.sub_apply, ← map_sub, hcoc, map_sub, LinearMap.sub_apply]
  calc _ = (B xy₁.1 (φ₂ (γ₂ w)) - B xy₁.2 (φ₂ (γ₂ w))) - B xy₁.1 (φ₂ w) + B xy₁.2 (γ₂ w) := by abel
    _ = (B (γ₁ xy₁.1) (φ₂ (γ₂ w)) - B (φ₁ xy₁.2) (φ₂ (γ₂ w))) -
          B xy₁.1 (φ₂ w) + B xy₁.2 (γ₂ w) := by rw [← hB]
    _ = _ := by abel

/-- Induced bilinear pairing on cohomology `H¹(K₁) × H¹(K₂) → H²(K₃)`. -/
def koszul2Cup11Cohomology (hcomm₂ : φ₂.comp γ₂ = γ₂.comp φ₂)
    (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y)) (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y)) :
    (LinearMap.ker (koszul2D1 (φ₁ - 1) (γ₁ - 1)) ⧸
        (LinearMap.range (koszul2D0 (φ₁ - 1) (γ₁ - 1))).comap
          (LinearMap.ker (koszul2D1 (φ₁ - 1) (γ₁ - 1))).subtype) →ₗ[R]
      (LinearMap.ker (koszul2D1 (φ₂ - 1) (γ₂ - 1)) ⧸
        (LinearMap.range (koszul2D0 (φ₂ - 1) (γ₂ - 1))).comap
          (LinearMap.ker (koszul2D1 (φ₂ - 1) (γ₂ - 1))).subtype) →ₗ[R]
      (M₃ ⧸ LinearMap.range (koszul2D1 (φ₃ - 1) (γ₃ - 1))) :=
  Submodule.liftQ _
    { toFun := fun a ↦
        Submodule.liftQ _
          ((LinearMap.range (koszul2D1 (φ₃ - 1) (γ₃ - 1))).mkQ.comp
            ((koszul2Cup11 B φ₂ γ₂ a.1).comp
              (LinearMap.ker (koszul2D1 (φ₂ - 1) (γ₂ - 1))).subtype))
          (by
            rintro ⟨xy₂, _⟩ ⟨w, hw⟩
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            have hw' : koszul2D0 (φ₂ - 1) (γ₂ - 1) w = xy₂ := hw
            rw [← hw', koszul2Cup11_d0_right B hcomm₂ hφ hγ a.2 w]; exact ⟨_, rfl⟩)
      map_add' := fun _ _ ↦ by ext _; simp [map_add]
      map_smul' := fun _ _ ↦ by ext _; simp [map_smul] }
    (by
      rintro ⟨xy₁, _⟩ ⟨z, hz⟩; rw [LinearMap.mem_ker]; ext ⟨xy₂, hxy₂⟩
      change (LinearMap.range (koszul2D1 (φ₃ - 1) (γ₃ - 1))).mkQ
        (koszul2Cup11 B φ₂ γ₂ xy₁ xy₂) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hz' : koszul2D0 (φ₁ - 1) (γ₁ - 1) z = xy₁ := hz
      rw [← hz', koszul2Cup11_d0_left B hφ hγ z hxy₂]; exact ⟨_, rfl⟩)

@[simp] theorem koszul2Cup11Cohomology_mk (hcomm₂ : φ₂.comp γ₂ = γ₂.comp φ₂)
    (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y)) (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y))
    (a : LinearMap.ker (koszul2D1 (φ₁ - 1) (γ₁ - 1)))
    (b : LinearMap.ker (koszul2D1 (φ₂ - 1) (γ₂ - 1))) :
    koszul2Cup11Cohomology B hcomm₂ hφ hγ (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (koszul2Cup11 B φ₂ γ₂ a.1 b.1) := rfl

end Cup2Proofs
end Cup2
end Koszul2

section Koszul3
variable {R : Type*} [CommRing R]

/-- Degree-1 equivalence identifying `Koszul3` with the mapping fiber of `w` on `Koszul2 u v`. -/
def koszul3Deg1Equiv (M : Type*) [AddCommGroup M] [Module R M] :
    (M × M × M) ≃ₗ[R] ((M × M) × M) where
  toFun x := ((x.1, x.2.1), x.2.2); invFun y := (y.1.1, y.1.2, y.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Degree-2 equivalence `(a', b', d') ↦ (-d', (b', a'))` identifying `Koszul3` with the mapping
fiber of `w` on `Koszul2 u v`. -/
def koszul3Deg2Equiv (M : Type*) [AddCommGroup M] [Module R M] :
    (M × M × M) ≃ₗ[R] (M × (M × M)) where
  toFun x := (-x.2.2, (x.2.1, x.1)); invFun y := (y.2.2, y.2.1, -y.1)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by ext <;> simp [add_comm]
  map_smul' _ _ := by simp

section Ops3
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Degree `0 → 1` differential `x ↦ (u x, v x, w x)` of the 3-variable Koszul complex. -/
def koszul3D0 (u v w : M →ₗ[R] M) : M →ₗ[R] M × M × M where
  toFun x := (u x, v x, w x)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]

/-- Degree `1 → 2` differential `(a, b, d) ↦ (w b - v d, w a - u d, u b - v a)`. -/
def koszul3D1 (u v w : M →ₗ[R] M) : M × M × M →ₗ[R] M × M × M where
  toFun x := (w x.2.1 - v x.2.2, w x.1 - u x.2.2, u x.2.1 - v x.1)
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, RingHom.id_apply]

/-- Degree `2 → 3` differential `(a', b', d') ↦ u a' - v b' - w d'`. -/
def koszul3D2 (u v w : M →ₗ[R] M) : M × M × M →ₗ[R] M where
  toFun x := u x.1 - v x.2.1 - w x.2.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, RingHom.id_apply]

@[simp] theorem koszul3D0_apply (u v w : M →ₗ[R] M) (x : M) :
    koszul3D0 u v w x = (u x, v x, w x) := rfl

@[simp] theorem koszul3D1_apply (u v w : M →ₗ[R] M) (x : M × M × M) :
    koszul3D1 u v w x = (w x.2.1 - v x.2.2, w x.1 - u x.2.2, u x.2.1 - v x.1) := rfl

@[simp] theorem koszul3D2_apply (u v w : M →ₗ[R] M) (x : M × M × M) :
    koszul3D2 u v w x = u x.1 - v x.2.1 - w x.2.2 := rfl

/-- Complex identity `d¹ ∘ d⁰ = 0` for pairwise commuting `u, v, w`. -/
theorem koszul3_d1_comp_d0 {u v w : M →ₗ[R] M}
    (huv : u.comp v = v.comp u) (huw : u.comp w = w.comp u) (hvw : v.comp w = w.comp v) (x : M) :
    koszul3D1 u v w (koszul3D0 u v w x) = 0 := by
  have h1 : u (v x) = v (u x) := LinearMap.congr_fun huv x
  have h2 : u (w x) = w (u x) := LinearMap.congr_fun huw x
  have h3 : v (w x) = w (v x) := LinearMap.congr_fun hvw x; simp [h1, h2, h3]

/-- Complex identity `d² ∘ d¹ = 0` for pairwise commuting `u, v, w`. -/
theorem koszul3_d2_comp_d1 {u v w : M →ₗ[R] M}
    (huv : u.comp v = v.comp u) (huw : u.comp w = w.comp u) (hvw : v.comp w = w.comp v)
    (x : M × M × M) : koszul3D2 u v w (koszul3D1 u v w x) = 0 := by
  have h1 : u (v x.2.2) = v (u x.2.2) := LinearMap.congr_fun huv x.2.2
  have h2 : u (w x.2.1) = w (u x.2.1) := LinearMap.congr_fun huw x.2.1
  have h3 : v (w x.1) = w (v x.1) := LinearMap.congr_fun hvw x.1
  simp only [koszul3D2_apply, koszul3D1_apply, map_sub, h1, h2, h3]; abel

@[simp] theorem koszul3Deg1Equiv_apply (x : M × M × M) :
    koszul3Deg1Equiv (R := R) M x = ((x.1, x.2.1), x.2.2) := rfl

@[simp] theorem koszul3Deg2Equiv_apply (x : M × M × M) :
    koszul3Deg2Equiv (R := R) M x = (-x.2.2, (x.2.1, x.1)) := rfl

theorem koszul3_mf_d0 (u v w : M →ₗ[R] M) (x : M) :
    koszul3Deg1Equiv (R := R) M (koszul3D0 u v w x) = (koszul2D0 u v x, w x) := rfl

theorem koszul3_mf_d1 (u v w : M →ₗ[R] M) (x : M × M × M) :
    koszul3Deg2Equiv (R := R) M (koszul3D1 u v w x) =
      (koszul2D1 u v (koszul3Deg1Equiv (R := R) M x).1,
        (w (koszul3Deg1Equiv (R := R) M x).1.1, w (koszul3Deg1Equiv (R := R) M x).1.2) -
          koszul2D0 u v (koszul3Deg1Equiv (R := R) M x).2) := by simp

theorem koszul3_mf_d2 (u v w : M →ₗ[R] M) (x : M × M × M) :
    koszul3D2 u v w x =
      w (koszul3Deg2Equiv (R := R) M x).1 - koszul2D1 u v (koszul3Deg2Equiv (R := R) M x).2 := by
  simp only [koszul3D2_apply, koszul3Deg2Equiv_apply, koszul2D1_apply, map_neg]; abel

/-- Degree `0 → 1` differential of the `c`-twisted 3-variable Koszul complex. -/
def twistedKoszul3D0 (φ γ δ : M →ₗ[R] M) : M →ₗ[R] M × M × M := koszul3D0 (φ - 1) (γ - 1) δ

/-- Degree `1 → 2` differential of the `c`-twisted 3-variable Koszul complex. -/
def twistedKoszul3D1 (c : R) (φ γ δ : M →ₗ[R] M) : M × M × M →ₗ[R] M × M × M where
  toFun x := (δ x.2.1 - (γ - 1) x.2.2, δ x.1 - (c • φ - 1) x.2.2, (φ - 1) x.2.1 - (γ - 1) x.1)
  map_add' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' _ _ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, RingHom.id_apply]

/-- Degree `2 → 3` differential of the `c`-twisted 3-variable Koszul complex. -/
def twistedKoszul3D2 (c : R) (φ γ δ : M →ₗ[R] M) : M × M × M →ₗ[R] M :=
  koszul3D2 (c • φ - 1) (γ - 1) δ

@[simp] theorem twistedKoszul3D0_apply (φ γ δ : M →ₗ[R] M) (x : M) :
    twistedKoszul3D0 φ γ δ x = ((φ - 1) x, (γ - 1) x, δ x) := rfl

@[simp] theorem twistedKoszul3D1_apply (c : R) (φ γ δ : M →ₗ[R] M) (x : M × M × M) :
    twistedKoszul3D1 c φ γ δ x =
      (δ x.2.1 - (γ - 1) x.2.2, δ x.1 - (c • φ - 1) x.2.2, (φ - 1) x.2.1 - (γ - 1) x.1) := rfl

@[simp] theorem twistedKoszul3D2_apply (c : R) (φ γ δ : M →ₗ[R] M) (x : M × M × M) :
    twistedKoszul3D2 c φ γ δ x = (c • φ - 1) x.1 - (γ - 1) x.2.1 - δ x.2.2 := rfl

theorem twistedKoszul3D1_one (φ γ δ : M →ₗ[R] M) :
    twistedKoszul3D1 (1 : R) φ γ δ = koszul3D1 (φ - 1) (γ - 1) δ := by ext x <;> simp

/-- Complex identity `d¹ ∘ d⁰ = 0` for the `c`-twisted 3-variable Koszul complex. -/
theorem twistedKoszul3_d1_comp_d0 {c : R} {φ γ δ : M →ₗ[R] M}
    (hφγ : φ.comp γ = γ.comp φ) (hδγ : δ.comp γ = γ.comp δ)
    (hδφ : δ.comp φ = c • (φ.comp δ)) (x : M) :
    twistedKoszul3D1 c φ γ δ (twistedKoszul3D0 φ γ δ x) = 0 := by
  have h1 : φ (γ x) = γ (φ x) := LinearMap.congr_fun hφγ x
  have h2 : δ (γ x) = γ (δ x) := LinearMap.congr_fun hδγ x
  have h3 : δ (φ x) = c • φ (δ x) := LinearMap.congr_fun hδφ x
  refine Prod.ext (by simp [one_apply_eq_self, h2])
    (Prod.ext (by simp [one_apply_eq_self, h3]) ?_)
  simp only [twistedKoszul3D1_apply, twistedKoszul3D0_apply, LinearMap.sub_apply,
    one_apply_eq_self, map_sub, h1, Prod.snd_zero]; abel

/-- Complex identity `d² ∘ d¹ = 0` for the `c`-twisted 3-variable Koszul complex. -/
theorem twistedKoszul3_d2_comp_d1 {c : R} {φ γ δ : M →ₗ[R] M}
    (hφγ : φ.comp γ = γ.comp φ) (hδγ : δ.comp γ = γ.comp δ)
    (hδφ : δ.comp φ = c • (φ.comp δ)) (x : M × M × M) :
    twistedKoszul3D2 c φ γ δ (twistedKoszul3D1 c φ γ δ x) = 0 := by
  have h1 : φ (γ x.2.2) = γ (φ x.2.2) := LinearMap.congr_fun hφγ x.2.2
  have h2 : δ (γ x.1) = γ (δ x.1) := LinearMap.congr_fun hδγ x.1
  have h3 : δ (φ x.2.1) = c • φ (δ x.2.1) := LinearMap.congr_fun hδφ x.2.1
  simp only [twistedKoszul3D2_apply, twistedKoszul3D1_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, smul_sub, h1, h2, h3]
  abel

end Ops3

section Cup3

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
variable [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

/-- Explicit degree `(1, 2) → 3` cup product on `c`-twisted 3-variable Koszul complexes:
`(a, b, d) ∪ (a', b', d') = -c • B a (φ₂ a') + B b (γ₂ b') + B d d'`. -/
def twistedKoszul3Cup12 (c : R) (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (φ₂ γ₂ : M₂ →ₗ[R] M₂) :
    (M₁ × M₁ × M₁) →ₗ[R] (M₂ × M₂ × M₂) →ₗ[R] M₃ :=
  LinearMap.mk₂ R
    (fun u v ↦ -(c • B u.1 (φ₂ v.1)) + B u.2.1 (γ₂ v.2.1) + B u.2.2 v.2.2)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
        smul_add, neg_add]; abel)
    (fun r _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add, smul_neg,
        smul_comm c r])
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, neg_add]; abel)
    (fun r _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_neg, smul_comm c r])

@[simp] theorem twistedKoszul3Cup12_apply (c : R) (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (φ₂ γ₂ : M₂ →ₗ[R] M₂)
    (u : M₁ × M₁ × M₁) (v : M₂ × M₂ × M₂) :
    twistedKoszul3Cup12 c B φ₂ γ₂ u v =
      -(c • B u.1 (φ₂ v.1)) + B u.2.1 (γ₂ v.2.1) + B u.2.2 v.2.2 := rfl

section Cup3Proofs

variable (c : R) (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
variable {φ₁ γ₁ δ₁ : M₁ →ₗ[R] M₁} {φ₂ γ₂ δ₂ : M₂ →ₗ[R] M₂} {φ₃ γ₃ δ₃ : M₃ →ₗ[R] M₃}

/-- Left coboundary vanishing modulo `im d²` for `twistedKoszul3Cup12`. -/
theorem twistedKoszul3Cup12_d0_left (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y))
    (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y))
    (hδ : ∀ x y, δ₃ (B x y) = B (δ₁ x) y + B x (δ₂ y))
    (z : M₁) {v : M₂ × M₂ × M₂} (hv : twistedKoszul3D2 c φ₂ γ₂ δ₂ v = 0) :
    twistedKoszul3Cup12 c B φ₂ γ₂ (twistedKoszul3D0 φ₁ γ₁ δ₁ z) v =
      twistedKoszul3D2 c φ₃ γ₃ δ₃ (-(B z v.1), -(B z v.2.1), -(B z v.2.2)) := by
  have hcoc : c • φ₂ v.1 - γ₂ v.2.1 - δ₂ v.2.2 = v.1 - v.2.1 := by
    simp only [twistedKoszul3D2_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self] at hv
    calc c • φ₂ v.1 - γ₂ v.2.1 - δ₂ v.2.2
        = (c • φ₂ v.1 - v.1 - (γ₂ v.2.1 - v.2.1) - δ₂ v.2.2) + (v.1 - v.2.1) := by abel
      _ = v.1 - v.2.1 := by rw [hv, zero_add]
  have hBcoc : c • B z (φ₂ v.1) - B z (γ₂ v.2.1) - B z (δ₂ v.2.2) = B z v.1 - B z v.2.1 := by
    rw [← map_smul, ← map_sub, ← map_sub, hcoc, map_sub]
  have hδz : B (δ₁ z) v.2.2 = δ₃ (B z v.2.2) - B z (δ₂ v.2.2) :=
    eq_sub_of_add_eq (hδ z v.2.2).symm
  simp only [twistedKoszul3Cup12_apply, twistedKoszul3D0_apply, twistedKoszul3D2_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_neg,
    hφ, hγ, hδz, smul_sub]
  calc _ = -(c • φ₃ (B z v.1)) + γ₃ (B z v.2.1) + δ₃ (B z v.2.2) +
          (c • B z (φ₂ v.1) - B z (γ₂ v.2.1) - B z (δ₂ v.2.2)) := by abel
    _ = -(c • φ₃ (B z v.1)) + γ₃ (B z v.2.1) + δ₃ (B z v.2.2) + (B z v.1 - B z v.2.1) := by
          rw [hBcoc]
    _ = _ := by abel

/-- Right coboundary vanishing modulo `im d²` for `twistedKoszul3Cup12`. -/
theorem twistedKoszul3Cup12_d1_right (hφγ₂ : φ₂.comp γ₂ = γ₂.comp φ₂)
    (hδγ₂ : δ₂.comp γ₂ = γ₂.comp δ₂) (hδφ₂ : δ₂.comp φ₂ = c • (φ₂.comp δ₂))
    (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y)) (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y))
    (hδ : ∀ x y, δ₃ (B x y) = B (δ₁ x) y + B x (δ₂ y))
    {u : M₁ × M₁ × M₁} (hu : twistedKoszul3D1 c φ₁ γ₁ δ₁ u = 0) (w : M₂ × M₂ × M₂) :
    twistedKoszul3Cup12 c B φ₂ γ₂ u (twistedKoszul3D1 c φ₂ γ₂ δ₂ w) =
      twistedKoszul3D2 c φ₃ γ₃ δ₃
        (B u.2.2 w.2.1 - B u.2.1 (γ₂ w.2.2), B u.2.2 w.1 - c • B u.1 (φ₂ w.2.2),
          B u.1 (φ₂ w.2.1) - B u.2.1 (γ₂ w.1)) := by
  have hu1 : δ₁ u.2.1 = γ₁ u.2.2 - u.2.2 := sub_eq_zero.mp (by
    simpa [one_apply_eq_self] using congrArg Prod.fst hu)
  have hu2 : δ₁ u.1 = c • φ₁ u.2.2 - u.2.2 := sub_eq_zero.mp (by
    simpa [one_apply_eq_self] using congrArg (fun t ↦ t.2.1) hu)
  have hu3 : γ₁ u.1 - φ₁ u.2.1 = u.1 - u.2.1 := by
    have h := congrArg (fun t ↦ t.2.2) hu
    simp only [twistedKoszul3D1_apply, LinearMap.sub_apply, one_apply_eq_self, Prod.snd_zero] at h
    calc γ₁ u.1 - φ₁ u.2.1 = -(φ₁ u.2.1 - u.2.1 - (γ₁ u.1 - u.1)) + (u.1 - u.2.1) := by abel
      _ = u.1 - u.2.1 := by rw [h, neg_zero, zero_add]
  have hφγz : φ₂ (γ₂ w.2.2) = γ₂ (φ₂ w.2.2) := LinearMap.congr_fun hφγ₂ w.2.2
  have hδγx : γ₂ (δ₂ w.1) = δ₂ (γ₂ w.1) := (LinearMap.congr_fun hδγ₂ w.1).symm
  have hδφy : c • φ₂ (δ₂ w.2.1) = δ₂ (φ₂ w.2.1) := (LinearMap.congr_fun hδφ₂ w.2.1).symm
  have hcB3 : c • B (γ₁ u.1) (φ₂ (γ₂ w.2.2)) - c • B (φ₁ u.2.1) (φ₂ (γ₂ w.2.2)) =
      c • B u.1 (φ₂ (γ₂ w.2.2)) - c • B u.2.1 (φ₂ (γ₂ w.2.2)) := by
    rw [← smul_sub, ← LinearMap.sub_apply, ← map_sub, hu3, map_sub, LinearMap.sub_apply, smul_sub]
  simp only [twistedKoszul3Cup12_apply, twistedKoszul3D1_apply, twistedKoszul3D2_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
  rw [← hφ u.2.2 w.2.1, ← hφ u.2.1 (γ₂ w.2.2), ← hγ u.2.2 w.1, ← hγ u.1 (φ₂ w.2.2),
    hδ u.1 (φ₂ w.2.1), hδ u.2.1 (γ₂ w.1), hu1, hu2, hδγx, ← hφγz]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
  rw [← map_smul (B u.1) c (φ₂ (δ₂ w.2.1)), hδφy]
  calc _ = (c • B u.1 (φ₂ (γ₂ w.2.2)) - c • B u.2.1 (φ₂ (γ₂ w.2.2))) -
          B u.1 (δ₂ (φ₂ w.2.1)) - c • B u.1 (φ₂ w.2.2) + B u.2.1 (δ₂ (γ₂ w.1)) +
          B u.2.1 (γ₂ w.2.2) + B u.2.2 (φ₂ w.2.1) - B u.2.2 w.2.1 -
          B u.2.2 (γ₂ w.1) + B u.2.2 w.1 := by abel
    _ = (c • B (γ₁ u.1) (φ₂ (γ₂ w.2.2)) - c • B (φ₁ u.2.1) (φ₂ (γ₂ w.2.2))) -
          B u.1 (δ₂ (φ₂ w.2.1)) - c • B u.1 (φ₂ w.2.2) + B u.2.1 (δ₂ (γ₂ w.1)) +
          B u.2.1 (γ₂ w.2.2) + B u.2.2 (φ₂ w.2.1) - B u.2.2 w.2.1 -
          B u.2.2 (γ₂ w.1) + B u.2.2 w.1 := by rw [← hcB3]
    _ = _ := by abel

/-- Induced bilinear pairing on cohomology `H¹(K₁) × H²(K₂) → H³(K₃)`. -/
def twistedKoszul3Cup12Cohomology (hφγ₂ : φ₂.comp γ₂ = γ₂.comp φ₂)
    (hδγ₂ : δ₂.comp γ₂ = γ₂.comp δ₂) (hδφ₂ : δ₂.comp φ₂ = c • (φ₂.comp δ₂))
    (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y)) (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y))
    (hδ : ∀ x y, δ₃ (B x y) = B (δ₁ x) y + B x (δ₂ y)) :
    (LinearMap.ker (twistedKoszul3D1 c φ₁ γ₁ δ₁) ⧸
        (LinearMap.range (twistedKoszul3D0 φ₁ γ₁ δ₁)).comap
          (LinearMap.ker (twistedKoszul3D1 c φ₁ γ₁ δ₁)).subtype) →ₗ[R]
      (LinearMap.ker (twistedKoszul3D2 c φ₂ γ₂ δ₂) ⧸
        (LinearMap.range (twistedKoszul3D1 c φ₂ γ₂ δ₂)).comap
          (LinearMap.ker (twistedKoszul3D2 c φ₂ γ₂ δ₂)).subtype) →ₗ[R]
      (M₃ ⧸ LinearMap.range (twistedKoszul3D2 c φ₃ γ₃ δ₃)) :=
  Submodule.liftQ _
    { toFun := fun u ↦
        Submodule.liftQ _
          ((LinearMap.range (twistedKoszul3D2 c φ₃ γ₃ δ₃)).mkQ.comp
            ((twistedKoszul3Cup12 c B φ₂ γ₂ u.1).comp
              (LinearMap.ker (twistedKoszul3D2 c φ₂ γ₂ δ₂)).subtype))
          (by
            rintro ⟨v, _⟩ ⟨w, hw⟩
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            have hw' : twistedKoszul3D1 c φ₂ γ₂ δ₂ w = v := hw
            rw [← hw', twistedKoszul3Cup12_d1_right c B hφγ₂ hδγ₂ hδφ₂ hφ hγ hδ u.2 w]
            exact ⟨_, rfl⟩)
      map_add' := fun _ _ ↦ by ext _; simp [map_add]
      map_smul' := fun _ _ ↦ by ext _; simp [map_smul] }
    (by
      rintro ⟨u, _⟩ ⟨z, hz⟩
      rw [LinearMap.mem_ker]; ext ⟨v, hv⟩
      change (LinearMap.range (twistedKoszul3D2 c φ₃ γ₃ δ₃)).mkQ
        (twistedKoszul3Cup12 c B φ₂ γ₂ u v) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hz' : twistedKoszul3D0 φ₁ γ₁ δ₁ z = u := hz
      rw [← hz', twistedKoszul3Cup12_d0_left c B hφ hγ hδ z hv]; exact ⟨_, rfl⟩)

@[simp] theorem twistedKoszul3Cup12Cohomology_mk (hφγ₂ : φ₂.comp γ₂ = γ₂.comp φ₂)
    (hδγ₂ : δ₂.comp γ₂ = γ₂.comp δ₂) (hδφ₂ : δ₂.comp φ₂ = c • (φ₂.comp δ₂))
    (hφ : ∀ x y, B (φ₁ x) (φ₂ y) = φ₃ (B x y)) (hγ : ∀ x y, B (γ₁ x) (γ₂ y) = γ₃ (B x y))
    (hδ : ∀ x y, δ₃ (B x y) = B (δ₁ x) y + B x (δ₂ y))
    (u : LinearMap.ker (twistedKoszul3D1 c φ₁ γ₁ δ₁))
    (v : LinearMap.ker (twistedKoszul3D2 c φ₂ γ₂ δ₂)) :
    twistedKoszul3Cup12Cohomology c B hφγ₂ hδγ₂ hδφ₂ hφ hγ hδ
        (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (twistedKoszul3Cup12 c B φ₂ γ₂ u.1 v.1) := rfl

end Cup3Proofs

end Cup3

end Koszul3

end KoszulComplex
