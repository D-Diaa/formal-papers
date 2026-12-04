module

public import PaperLib.NumberTheory.ChiralDeRham.TopologicalSuperconformal.PolyDeRham
public import Mathlib.RingTheory.LaurentSeries

/-!
# Mirror Involution and Formal Laurent Batalin–Vilkovisky Quasi-Isomorphism

This module develops two structural constructions on topologically twisted `N = 2` superconformal
mode algebras and conformal-weight homotopy complexes:

1. **Mode-level mirror involution (`Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwist`)**:
   over any commutative ring `R`, twisting a `TopologicalSuperconformalAlgebra R V` by
   `L'_m = L_m + (m + 1) • J_m`, `J'_m = -J_m`, `Q'_m = G_{m-1}`, and `G'_m = Q_{m+1}` preserves
   all defining topological `N = 2` mode brackets at the same topological rank `rankParam`, fixes
   the translation generator `L_{-1}`, defines a strict involution (`mirrorTwist_mirrorTwist`), and
   shifts the conformal grading nontrivially on `loopWittDeRham`.
2. **Formal Laurent `((ħ))` Batalin–Vilkovisky complexes and `ħ⁻¹`-homotopy quasi-isomorphism**:
   on Mathlib's formal Laurent series module `HahnSeries ℤ V` (with `LaurentSeries R`-linear
   compatibility on `HahnModule ℤ R V`), we construct coefficientwise functoriality `hahnMap`,
   formal `ħ^m`-shifts `hahnShift`, and the deformed BV differential `laurentBVDiff d Δ = d + ħ Δ`.
   Over any commutative `ℚ`-algebra `R`, when `(Δ, Q₀)` is a conformal homotopy pair on `(V, 𝒲)`
   and `d` preserves `𝒲` while anticommuting with `Q₀`, `laurentBVHomotopy 𝒲 Q₀ =
   ħ⁻¹ msvHomotopy 𝒲 Q₀` furnishes an exact chain deformation retract onto weight `0`, inducing
   `laurentBVCohomologyLinearEquiv` (and its `LaurentSeries R`-linear upgrade
   `laurentModuleBVCohomologyLinearEquiv`).

## Main declarations

- `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwist`,
  `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwist_mirrorTwist`,
  `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwistEquiv`,
  `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwist_L_neg_one`,
  `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwist_loopWittDeRham_ne`:
  mode-level mirror involution on topological `N = 2` superconformal algebras and non-invariance on
  `loopWittDeRham`.
- `Superalgebra.hahnMap`, `Superalgebra.hahnEquiv`, `Superalgebra.hahnShift`,
  `Superalgebra.hahnModuleMap`, `Superalgebra.hahnModuleShift`,
  `Superalgebra.of_symm_single_one_smul_eq_hahnShift`:
  coefficientwise functoriality, formal `ħ^m`-shifts on `HahnSeries ℤ V`, and `LaurentSeries R`-
  linear compatibility on `HahnModule ℤ R V`.
- `Superalgebra.laurentBVDiff`, `Superalgebra.laurentBVDiff_sq`,
  `Superalgebra.hahnMap_intertwine_laurentBVDiff`, `Superalgebra.laurentBVHomotopy`,
  `Superalgebra.d_comp_msvHomotopy_add`, `Superalgebra.laurentBVDiff_comp_laurentBVHomotopy_add`,
  `Superalgebra.laurentBVCohomologyLinearEquiv`,
  `Superalgebra.laurentModuleBVCohomologyLinearEquiv`:
  formal Laurent BV differentials, exact `ħ⁻¹`-contracting homotopy, and weight-zero cohomology
  isomorphisms.
- `Superalgebra.polyDeRhamLaurentBVCohomologyEquiv`,
  `Superalgebra.instNontrivialPolyDeRhamLaurentBVCohomology`,
  `Superalgebra.laurentBVDiff_polyDeRham_sq_ne_zero`:
  rational polynomial de Rham witness identifying `endCohomology (laurentBVDiff 0 (polyDeRhamD ℚ))`
  with `LaurentSeries ℚ` and sharpness witness for `laurentBVDiff_sq`.
-/

@[expose] public section

namespace Superalgebra

/-! ### Mode-level mirror involution on topological `N = 2` superconformal algebras -/

namespace TopologicalSuperconformalAlgebra

section MirrorTwist
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

private lemma choose_one_sub_two (m : ℤ) : Ring.choose (1 - m) 2 = Ring.choose m 2 := by
  have h := Ring.choose_neg (m - 1) 2
  have hneg : -(m - 1) = 1 - m := by abel
  have hadd : m - 1 + (2 : ℕ) - 1 = m := by lia
  have hp : Int.negOnePow ((2 : ℕ) : ℤ) = 1 := by decide
  rw [hneg, hadd, hp, one_smul] at h
  exact h

private lemma mirrorTwist_comm_J_Q (A : TopologicalSuperconformalAlgebra R V) (m n : ℤ) :
    (-A.J m) * A.G (n - 1) - A.G (n - 1) * (-A.J m) = A.G (m + n - 1) := by
  calc
    (-A.J m) * A.G (n - 1) - A.G (n - 1) * (-A.J m) =
        -(A.J m * A.G (n - 1) - A.G (n - 1) * A.J m) := by simp only [neg_mul, mul_neg]; abel
    _ = -(-A.G (m + (n - 1))) := by rw [A.comm_J_G]
    _ = A.G (m + n - 1) := by rw [neg_neg, ← add_sub_assoc]

private lemma mirrorTwist_comm_J_G (A : TopologicalSuperconformalAlgebra R V) (m n : ℤ) :
    (-A.J m) * A.Q (n + 1) - A.Q (n + 1) * (-A.J m) = -A.Q (m + n + 1) := by
  calc
    (-A.J m) * A.Q (n + 1) - A.Q (n + 1) * (-A.J m) =
        -(A.J m * A.Q (n + 1) - A.Q (n + 1) * A.J m) := by simp only [neg_mul, mul_neg]; abel
    _ = -A.Q (m + (n + 1)) := by rw [A.comm_J_Q]
    _ = -A.Q (m + n + 1) := by rw [add_assoc]

private lemma mirrorTwist_comm_L_G (A : TopologicalSuperconformalAlgebra R V) (m n : ℤ) :
    (A.L m + (m + 1) • A.J m) * A.Q (n + 1) - A.Q (n + 1) * (A.L m + (m + 1) • A.J m) =
      (m - n) • A.Q (m + n + 1) := by
  have hsub :
      (A.L m + (m + 1) • A.J m) * A.Q (n + 1) - A.Q (n + 1) * (A.L m + (m + 1) • A.J m) =
        (A.L m * A.Q (n + 1) - A.Q (n + 1) * A.L m) +
          (m + 1) • (A.J m * A.Q (n + 1) - A.Q (n + 1) * A.J m) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  rw [hsub, A.comm_L_Q m (n + 1), A.comm_J_Q m (n + 1), ← add_assoc, ← add_zsmul]
  have hcoef : -(n + 1) + (m + 1) = m - n := by lia
  rw [hcoef]

private lemma mirrorTwist_anticomm_Q_G (A : TopologicalSuperconformalAlgebra R V) (m n : ℤ) :
    A.G (m - 1) * A.Q (n + 1) + A.Q (n + 1) * A.G (m - 1) =
      (A.L (m + n) + (m + n + 1) • A.J (m + n)) + m • (-A.J (m + n)) +
        if m + n = 0 then Ring.choose m 2 • (A.rankParam • 1) else 0 := by
  rw [add_comm (A.G (m - 1) * A.Q (n + 1)), A.anticomm_Q_G (n + 1) (m - 1)]
  have hmn : n + 1 + (m - 1) = m + n := by lia
  have hJ :
      (A.L (m + n) + (m + n + 1) • A.J (m + n)) + m • (-A.J (m + n)) =
        A.L (m + n) + (n + 1) • A.J (m + n) := by
    rw [smul_neg, ← neg_zsmul, add_assoc, ← add_zsmul]
    have hc : m + n + 1 + -m = n + 1 := by lia
    rw [hc]
  rw [hmn, hJ]
  split_ifs with h0
  · have hn1 : n + 1 = 1 - m := by lia
    rw [hn1, choose_one_sub_two]
  · rfl

/-- The **mirror twist** of `A : TopologicalSuperconformalAlgebra R V`, defined by
`L'_m = L_m + (m + 1) • J_m`, `J'_m = -J_m`, `Q'_m = G_{m-1}`, and `G'_m = Q_{m+1}` at the same
topological rank `rankParam`. -/
def mirrorTwist (A : TopologicalSuperconformalAlgebra R V) :
    TopologicalSuperconformalAlgebra R V where
  L m := A.L m + (m + 1) • A.J m
  J m := -A.J m
  Q m := A.G (m - 1)
  G m := A.Q (m + 1)
  rankParam := A.rankParam
  Q_sq m := A.G_sq (m - 1)
  Q_anticomm m n := A.G_anticomm (m - 1) (n - 1)
  G_sq m := A.Q_sq (m + 1)
  G_anticomm m n := A.Q_anticomm (m + 1) (n + 1)
  comm_J_J m n := by simpa [neg_mul_neg] using A.comm_J_J m n
  comm_J_Q m n := by exact mirrorTwist_comm_J_Q A m n
  comm_J_G m n := by exact mirrorTwist_comm_J_G A m n
  comm_L_G m n := by exact mirrorTwist_comm_L_G A m n
  anticomm_Q_G m n := by exact mirrorTwist_anticomm_Q_G A m n

/-- Definitional unfolding of `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwist`. -/
theorem mirrorTwist_def (A : TopologicalSuperconformalAlgebra R V) :
    A.mirrorTwist =
      { L := fun m ↦ A.L m + (m + 1) • A.J m
        J := fun m ↦ -A.J m
        Q := fun m ↦ A.G (m - 1)
        G := fun m ↦ A.Q (m + 1)
        rankParam := A.rankParam
        Q_sq := fun m ↦ A.G_sq (m - 1)
        Q_anticomm := fun m n ↦ A.G_anticomm (m - 1) (n - 1)
        G_sq := fun m ↦ A.Q_sq (m + 1)
        G_anticomm := fun m n ↦ A.Q_anticomm (m + 1) (n + 1)
        comm_J_J := A.mirrorTwist.comm_J_J
        comm_J_Q := A.mirrorTwist.comm_J_Q
        comm_J_G := A.mirrorTwist.comm_J_G
        comm_L_G := A.mirrorTwist.comm_L_G
        anticomm_Q_G := A.mirrorTwist.anticomm_Q_G } := rfl

@[simp, grind =] theorem mirrorTwist_L (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    A.mirrorTwist.L m = A.L m + (m + 1) • A.J m := rfl

@[simp, grind =] theorem mirrorTwist_J (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    A.mirrorTwist.J m = -A.J m := rfl

@[simp, grind =] theorem mirrorTwist_Q (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    A.mirrorTwist.Q m = A.G (m - 1) := rfl

@[simp, grind =] theorem mirrorTwist_G (A : TopologicalSuperconformalAlgebra R V) (m : ℤ) :
    A.mirrorTwist.G m = A.Q (m + 1) := rfl

@[simp, grind =] theorem mirrorTwist_rankParam (A : TopologicalSuperconformalAlgebra R V) :
    A.mirrorTwist.rankParam = A.rankParam := rfl

/-- The mirror twist fixes the translation Virasoro mode `L_{-1}`. -/
theorem mirrorTwist_L_neg_one (A : TopologicalSuperconformalAlgebra R V) :
    A.mirrorTwist.L (-1) = A.L (-1) := by simp

/-- At conformal mode zero, `A.mirrorTwist.L 0 = A.L 0 + A.J 0`. -/
theorem mirrorTwist_L_zero (A : TopologicalSuperconformalAlgebra R V) :
    A.mirrorTwist.L 0 = A.L 0 + A.J 0 := by simp

/-- The mirror twist is a strict involution on `TopologicalSuperconformalAlgebra R V`. -/
@[simp, grind =] theorem mirrorTwist_mirrorTwist (A : TopologicalSuperconformalAlgebra R V) :
    A.mirrorTwist.mirrorTwist = A := by ext m <;> simp [smul_neg]

/-- Compatibility of `mirrorTwist` with `LinearEquiv` transport `congr`. -/
theorem mirrorTwist_congr (e : V ≃ₗ[R] W) (A : TopologicalSuperconformalAlgebra R V) :
    (A.congr e).mirrorTwist = A.mirrorTwist.congr e := by
  ext m w <;> simp [congr_L_apply, congr_J_apply, congr_Q_apply, congr_G_apply, map_zsmul]

variable (R V) in
/-- The mirror twist bundled as a self-equivalence of `TopologicalSuperconformalAlgebra R V`. -/
def mirrorTwistEquiv :
    TopologicalSuperconformalAlgebra R V ≃ TopologicalSuperconformalAlgebra R V where
  toFun := mirrorTwist
  invFun := mirrorTwist
  left_inv := mirrorTwist_mirrorTwist
  right_inv := mirrorTwist_mirrorTwist

/-- Definitional unfolding of `Superalgebra.TopologicalSuperconformalAlgebra.mirrorTwistEquiv`. -/
theorem mirrorTwistEquiv_def :
    mirrorTwistEquiv R V =
      { toFun := mirrorTwist, invFun := mirrorTwist,
        left_inv := mirrorTwist_mirrorTwist, right_inv := mirrorTwist_mirrorTwist } := rfl

@[simp, grind =] theorem mirrorTwistEquiv_apply (A : TopologicalSuperconformalAlgebra R V) :
    mirrorTwistEquiv R V A = A.mirrorTwist := rfl

@[simp, grind =] theorem mirrorTwistEquiv_symm :
    (mirrorTwistEquiv R V).symm = mirrorTwistEquiv R V := rfl

/-- Inverse application of `mirrorTwistEquiv R V`. -/
theorem mirrorTwistEquiv_symm_apply (A : TopologicalSuperconformalAlgebra R V) :
    (mirrorTwistEquiv R V).symm A = A.mirrorTwist := rfl

/-- Dual conformal homotopy pair `(A.G 0, A.Q 0)` from a `TopologicalSuperconformalAlgebra`. -/
theorem isConformalHomotopyPair_G_zero (A : TopologicalSuperconformalAlgebra R V)
    (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]
    (hG : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → A.G 0 v ∈ 𝒲 n)
    (hQ : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → A.Q 0 v ∈ 𝒲 n)
    (hL : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → A.L 0 v = (n : R) • v) :
    IsConformalHomotopyPair 𝒲 (A.G 0) (A.Q 0) where
  dCh_mem := hG
  G₀_mem := hQ
  dCh_sq := A.G_sq 0
  anticomm_on_weight n {v} hv := by
    change (A.G 0 * A.Q 0 + A.Q 0 * A.G 0) v = (n : R) • v
    rw [add_comm, A.anticomm_Q_zero_G_zero, hL n hv]

end MirrorTwist

section MirrorTwistLoopWitt
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, the mirror twist shifts `(loopWittDeRham R).L 0`
nontrivially. -/
theorem mirrorTwist_loopWittDeRham_L_zero_ne :
    (loopWittDeRham R).mirrorTwist.L 0 ≠ (loopWittDeRham R).L 0 := fun h ↦ by
  rw [mirrorTwist_L, zero_add, one_smul, add_eq_left] at h
  exact loopWittDeRham_J_ne_zero R 0 h

/-- Over any nontrivial commutative ring `R`, `(loopWittDeRham R).mirrorTwist` is distinct from
`loopWittDeRham R`. -/
theorem mirrorTwist_loopWittDeRham_ne :
    (loopWittDeRham R).mirrorTwist ≠ loopWittDeRham R := fun h ↦
  mirrorTwist_loopWittDeRham_L_zero_ne R
    (congrFun (congrArg TopologicalSuperconformalAlgebra.L h) 0)

end MirrorTwistLoopWitt

end TopologicalSuperconformalAlgebra

/-! ### Functoriality and formal `ħ^m`-shifts on `HahnSeries ℤ V` and `HahnModule ℤ R V` -/

section HahnFunctoriality
variable {R U V W : Type*} [Semiring R] [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Coefficientwise `R`-linear functoriality `HahnSeries ℤ V →ₗ[R] HahnSeries ℤ W`. -/
def hahnMap (f : V →ₗ[R] W) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ W where
  toFun x := x.map f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `Superalgebra.hahnMap`. -/
theorem hahnMap_def (f : V →ₗ[R] W) :
    hahnMap f =
      { toFun := fun x ↦ x.map f
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp } := rfl

@[simp, grind =] theorem coeff_hahnMap (f : V →ₗ[R] W) (x : HahnSeries ℤ V) (k : ℤ) :
    (hahnMap f x).coeff k = f (x.coeff k) := rfl

@[simp, grind =] theorem hahnMap_id : hahnMap (LinearMap.id : V →ₗ[R] V) = LinearMap.id := by
  ext; rfl

/-- `hahnMap` preserves composition of `R`-linear maps. -/
theorem hahnMap_comp (g : W →ₗ[R] U) (f : V →ₗ[R] W) :
    hahnMap (g ∘ₗ f) = hahnMap g ∘ₗ hahnMap f := by ext; rfl

/-- `hahnMap` is additive in the linear map argument. -/
theorem hahnMap_add (f g : V →ₗ[R] W) : hahnMap (f + g) = hahnMap f + hahnMap g := by ext; rfl

@[simp, grind =] theorem hahnMap_zero : hahnMap (0 : V →ₗ[R] W) = 0 := by ext; rfl

@[simp, grind =] theorem hahnMap_single (f : V →ₗ[R] W) (k : ℤ) (v : V) :
    hahnMap f (HahnSeries.single k v) = HahnSeries.single k (f v) := by
  ext n; by_cases h : n = k <;> simp [h]

/-- Functorial `R`-linear equivalence `HahnSeries ℤ V ≃ₗ[R] HahnSeries ℤ W` from `e : V ≃ₗ[R] W`. -/
def hahnEquiv (e : V ≃ₗ[R] W) : HahnSeries ℤ V ≃ₗ[R] HahnSeries ℤ W :=
  LinearEquiv.ofLinearMap (hahnMap e.toLinearMap) (hahnMap e.symm.toLinearMap)
    (by rw [← hahnMap_comp, e.comp_symm, hahnMap_id])
    (by rw [← hahnMap_comp, e.symm_comp, hahnMap_id])

/-- Definitional unfolding of `Superalgebra.hahnEquiv`. -/
theorem hahnEquiv_def (e : V ≃ₗ[R] W) :
    hahnEquiv e =
      LinearEquiv.ofLinearMap (hahnMap e.toLinearMap) (hahnMap e.symm.toLinearMap)
        (by rw [← hahnMap_comp, e.comp_symm, hahnMap_id])
        (by rw [← hahnMap_comp, e.symm_comp, hahnMap_id]) := rfl

@[simp, grind =] theorem coeff_hahnEquiv (e : V ≃ₗ[R] W) (x : HahnSeries ℤ V) (k : ℤ) :
    (hahnEquiv e x).coeff k = e (x.coeff k) := rfl

@[simp, grind =] theorem hahnEquiv_symm (e : V ≃ₗ[R] W) :
    (hahnEquiv e).symm = hahnEquiv e.symm := rfl

/-- Underlying `R`-linear map of `hahnEquiv e`. -/
theorem toLinearMap_hahnEquiv (e : V ≃ₗ[R] W) :
    (hahnEquiv e).toLinearMap = hahnMap e.toLinearMap := rfl

/-- The `R`-linear formal `ħ^m`-shift on `HahnSeries ℤ V` (`(hahnShift m x).coeff k =
x.coeff (k - m)`), modeling multiplication by `ħ^m = HahnSeries.single m 1`. -/
def hahnShift (m : ℤ) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V where
  toFun x :=
    { coeff := fun k ↦ x.coeff (k - m)
      isPWO_support' :=
        (x.isPWO_support.image_of_monotone fun _ _ h ↦ add_le_add_right h m).mono
          fun k hk ↦ ⟨k - m, hk, add_sub_cancel m k⟩ }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional unfolding of `Superalgebra.hahnShift`. -/
theorem hahnShift_def (m : ℤ) :
    (hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) =
      { toFun := fun x ↦
          { coeff := fun k ↦ x.coeff (k - m)
            isPWO_support' :=
              (x.isPWO_support.image_of_monotone fun _ _ h ↦ add_le_add_right h m).mono
                fun k hk ↦ ⟨k - m, hk, add_sub_cancel m k⟩ }
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl } := rfl

@[simp, grind =] theorem coeff_hahnShift (m : ℤ) (x : HahnSeries ℤ V) (k : ℤ) :
    ((hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) x).coeff k = x.coeff (k - m) := rfl

@[simp, grind =] theorem hahnShift_zero :
    (hahnShift 0 : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) = LinearMap.id := by ext; simp

/-- Formal `ħ^m`-shifts convert addition of exponents into linear-map composition. -/
theorem hahnShift_add (m n : ℤ) :
    (hahnShift (m + n) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) = hahnShift m ∘ₗ hahnShift n := by
  ext; simp [sub_sub]

/-- Composition of formal `ħ`-shifts adds their integer exponents. -/
theorem hahnShift_comp_hahnShift (m n : ℤ) :
    (hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) ∘ₗ hahnShift n = hahnShift (m + n) :=
  (hahnShift_add m n).symm

/-- Every formal `ħ^m`-shift commutes with coefficientwise functoriality `hahnMap f`. -/
theorem hahnShift_comp_hahnMap (f : V →ₗ[R] W) (m : ℤ) :
    hahnShift m ∘ₗ hahnMap f = hahnMap f ∘ₗ hahnShift m := by ext; rfl

@[simp, grind =] theorem hahnShift_single (m n : ℤ) (v : V) :
    (hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) (HahnSeries.single n v) =
      HahnSeries.single (n + m) v := by
  ext k
  by_cases h : k = n + m
  · subst h; simp
  · simp [h, show k - m ≠ n by lia]

/-- Compatibility of `hahnShift m` with scalar multiplication by
`HahnSeries.single m (1 : R) : LaurentSeries R` on `HahnModule ℤ R V`. -/
theorem of_symm_single_one_smul_eq_hahnShift (m : ℤ) (x : HahnSeries ℤ V) :
    (HahnModule.of R).symm ((HahnSeries.single m (1 : R) : LaurentSeries R) • HahnModule.of R x) =
      (hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) x := by
  ext k
  have hk : k = m +ᵥ (k - m) := by simp [vadd_eq_add]
  conv_lhs => rw [hk]
  rw [HahnModule.coeff_single_smul_vadd, one_smul]
  rfl

/-- Compatibility of `hahnShift m` with scalar multiplication by `HahnSeries.single m (1 : R)` on
`y : HahnModule ℤ R V`. -/
theorem of_symm_single_one_smul (m : ℤ) (y : HahnModule ℤ R V) :
    (HahnModule.of R).symm ((HahnSeries.single m (1 : R) : LaurentSeries R) • y) =
      (hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) ((HahnModule.of R).symm y) := by
  conv_lhs => rw [← (HahnModule.of R).apply_symm_apply y]
  exact of_symm_single_one_smul_eq_hahnShift m ((HahnModule.of R).symm y)

/-- On `HahnModule ℤ R V`, `hahnShift m` coincides with scalar multiplication by
`HahnSeries.single m (1 : R) : LaurentSeries R`. -/
theorem of_hahnShift_of_symm (m : ℤ) (y : HahnModule ℤ R V) :
    HahnModule.of R ((hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) ((HahnModule.of R).symm y))
      = (HahnSeries.single m (1 : R) : LaurentSeries R) • y :=
  (HahnModule.of R).symm.injective <| by
    rw [(HahnModule.of R).symm_apply_apply, of_symm_single_one_smul]

/-- Coefficientwise functoriality `hahnMap f` upgraded to a `LaurentSeries R`-linear map
`HahnModule ℤ R V →ₗ[LaurentSeries R] HahnModule ℤ R W`. -/
noncomputable def hahnModuleMap (f : V →ₗ[R] W) :
    HahnModule ℤ R V →ₗ[LaurentSeries R] HahnModule ℤ R W where
  toFun y := HahnModule.of R (hahnMap f ((HahnModule.of R).symm y))
  map_add' _ _ := by apply HahnModule.ext; ext; simp
  map_smul' p y := by
    apply HahnModule.ext; ext k
    let z : HahnModule ℤ R W := HahnModule.of R (hahnMap f ((HahnModule.of R).symm y))
    have hsub : ((HahnModule.of R).symm z).support ⊆ ((HahnModule.of R).symm y).support :=
      fun a ha h0 ↦ ha (by simp [z, coeff_hahnMap, h0])
    change f (((HahnModule.of R).symm (p • y)).coeff k) = ((HahnModule.of R).symm (p • z)).coeff k
    rw [HahnModule.coeff_smul,
      HahnModule.coeff_smul_right (y := z) ((HahnModule.of R).symm y).isPWO_support hsub, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [z]

/-- Definitional unfolding of `Superalgebra.hahnModuleMap`. -/
theorem hahnModuleMap_def (f : V →ₗ[R] W) :
    hahnModuleMap f =
      { toFun := fun y ↦ HahnModule.of R (hahnMap f ((HahnModule.of R).symm y))
        map_add' := (hahnModuleMap f).map_add'
        map_smul' := (hahnModuleMap f).map_smul' } := rfl

@[simp, grind =] theorem of_symm_hahnModuleMap (f : V →ₗ[R] W) (y : HahnModule ℤ R V) :
    (HahnModule.of R).symm (hahnModuleMap f y) = hahnMap f ((HahnModule.of R).symm y) := rfl

@[simp, grind =] theorem hahnModuleMap_of (f : V →ₗ[R] W) (x : HahnSeries ℤ V) :
    hahnModuleMap f (HahnModule.of R x) = HahnModule.of R (hahnMap f x) := rfl

@[simp, grind =] theorem hahnModuleMap_id :
    hahnModuleMap (LinearMap.id : V →ₗ[R] V) = LinearMap.id := by ext; simp

/-- `hahnModuleMap` preserves composition of `R`-linear maps. -/
theorem hahnModuleMap_comp (g : W →ₗ[R] U) (f : V →ₗ[R] W) :
    hahnModuleMap (g ∘ₗ f) = hahnModuleMap g ∘ₗ hahnModuleMap f := by ext; simp [hahnMap_comp]

end HahnFunctoriality

section HahnFunctorialityGroup
variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- `hahnMap` commutes with negation of linear maps. -/
theorem hahnMap_neg (f : V →ₗ[R] W) : hahnMap (-f) = -hahnMap f := by ext; rfl

/-- `hahnMap` commutes with subtraction of linear maps. -/
theorem hahnMap_sub (f g : V →ₗ[R] W) : hahnMap (f - g) = hahnMap f - hahnMap g := by ext; rfl

end HahnFunctorialityGroup

section HahnModuleComm
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Formal `ħ^m`-shift upgraded to a `LaurentSeries R`-linear endomorphism on `HahnModule ℤ R V`. -/
noncomputable def hahnModuleShift (m : ℤ) :
    HahnModule ℤ R V →ₗ[LaurentSeries R] HahnModule ℤ R V :=
  LinearMap.lsmul (LaurentSeries R) (HahnModule ℤ R V) (HahnSeries.single m (1 : R))

/-- Definitional unfolding of `Superalgebra.hahnModuleShift`. -/
theorem hahnModuleShift_def (m : ℤ) :
    (hahnModuleShift m : HahnModule ℤ R V →ₗ[LaurentSeries R] HahnModule ℤ R V) =
      LinearMap.lsmul (LaurentSeries R) (HahnModule ℤ R V) (HahnSeries.single m (1 : R)) := rfl

@[simp, grind =] theorem hahnModuleShift_apply (m : ℤ) (y : HahnModule ℤ R V) :
    hahnModuleShift m y = (HahnSeries.single m (1 : R) : LaurentSeries R) • y := rfl

/-- Underlying `HahnSeries ℤ V` action of `hahnModuleShift m` equals `hahnShift m`. -/
theorem of_symm_hahnModuleShift (m : ℤ) (y : HahnModule ℤ R V) :
    (HahnModule.of R).symm (hahnModuleShift m y) =
      (hahnShift m : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V) ((HahnModule.of R).symm y) :=
  of_symm_single_one_smul m y

end HahnModuleComm

/-! ### Formal Laurent Batalin–Vilkovisky differentials and functorial intertwining -/

section LaurentBVDiff
variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The formal Laurent Batalin–Vilkovisky differential `d + ħ Δ` on `HahnSeries ℤ V`, defined as
`hahnMap d + hahnShift 1 ∘ₗ hahnMap Δ`. -/
def laurentBVDiff (d Δ : V →ₗ[R] V) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V :=
  hahnMap d + hahnShift 1 ∘ₗ hahnMap Δ

/-- Definitional unfolding of `Superalgebra.laurentBVDiff`. -/
theorem laurentBVDiff_def (d Δ : V →ₗ[R] V) :
    laurentBVDiff d Δ = hahnMap d + hahnShift 1 ∘ₗ hahnMap Δ := rfl

@[simp, grind =] theorem coeff_laurentBVDiff (d Δ : V →ₗ[R] V) (x : HahnSeries ℤ V) (k : ℤ) :
    (laurentBVDiff d Δ x).coeff k = d (x.coeff k) + Δ (x.coeff (k - 1)) := rfl

/-- When `d = 0`, `laurentBVDiff 0 Δ` reduces to `hahnShift 1 ∘ₗ hahnMap Δ`. -/
theorem laurentBVDiff_zero_left (Δ : V →ₗ[R] V) :
    laurentBVDiff 0 Δ = hahnShift 1 ∘ₗ hahnMap Δ := by simp [laurentBVDiff]

/-- When `Δ = 0`, `laurentBVDiff d 0` reduces to `hahnMap d`. -/
theorem laurentBVDiff_zero_right (d : V →ₗ[R] V) :
    laurentBVDiff d 0 = hahnMap d := by simp [laurentBVDiff]

/-- When both `d = 0` and `Δ = 0`, `laurentBVDiff 0 0 = 0`. -/
theorem laurentBVDiff_zero_zero :
    laurentBVDiff (0 : V →ₗ[R] V) 0 = 0 := by simp [laurentBVDiff]

/-- On `HahnModule ℤ R V`, `laurentBVDiff d Δ` acts as `d + (single 1 1 : LaurentSeries R) • Δ`. -/
theorem of_laurentBVDiff (d Δ : V →ₗ[R] V) (x : HahnSeries ℤ V) :
    HahnModule.of R (laurentBVDiff d Δ x) =
      hahnModuleMap d (HahnModule.of R x) +
        (HahnSeries.single 1 (1 : R) : LaurentSeries R) •
          hahnModuleMap Δ (HahnModule.of R x) := by
  apply (HahnModule.of R).symm.injective
  simp [laurentBVDiff_def, of_symm_single_one_smul]

/-- **Square-Zero Theorem for `laurentBVDiff`**: if `d² = 0`, `Δ² = 0`, and `d Δ + Δ d = 0`, then
`laurentBVDiff d Δ` squares to zero on `HahnSeries ℤ V`. -/
theorem laurentBVDiff_sq {d Δ : V →ₗ[R] V} (hd : d ∘ₗ d = 0) (hΔ : Δ ∘ₗ Δ = 0)
    (hanti : d ∘ₗ Δ + Δ ∘ₗ d = 0) :
    laurentBVDiff d Δ ∘ₗ laurentBVDiff d Δ = 0 := by
  ext x k
  simp only [LinearMap.comp_apply, coeff_laurentBVDiff, map_add, HahnSeries.coeff_zero,
    LinearMap.zero_apply]
  have hdd : d (d (x.coeff k)) = 0 := LinearMap.congr_fun hd (x.coeff k)
  have hΔΔ : Δ (Δ (x.coeff (k - 1 - 1))) = 0 := LinearMap.congr_fun hΔ (x.coeff (k - 1 - 1))
  have hdΔ : d (Δ (x.coeff (k - 1))) + Δ (d (x.coeff (k - 1))) = 0 :=
    LinearMap.congr_fun hanti (x.coeff (k - 1))
  rw [hdd, hΔΔ, zero_add, add_zero, hdΔ]

/-- Functorial intertwining of `laurentBVDiff`: any `R`-linear map `φ : V →ₗ[R] W` intertwining
`(dV, dW)` and `(ΔV, ΔW)` induces a chain map `hahnMap φ`. -/
theorem hahnMap_intertwine_laurentBVDiff {dV ΔV : V →ₗ[R] V} {dW ΔW : W →ₗ[R] W}
    (φ : V →ₗ[R] W) (hd : φ ∘ₗ dV = dW ∘ₗ φ) (hΔ : φ ∘ₗ ΔV = ΔW ∘ₗ φ) :
    hahnMap φ ∘ₗ laurentBVDiff dV ΔV = laurentBVDiff dW ΔW ∘ₗ hahnMap φ := by
  ext x k
  simp only [LinearMap.comp_apply, coeff_hahnMap, coeff_laurentBVDiff, map_add]
  have h1 : φ (dV (x.coeff k)) = dW (φ (x.coeff k)) := LinearMap.congr_fun hd (x.coeff k)
  have h2 : φ (ΔV (x.coeff (k - 1))) = ΔW (φ (x.coeff (k - 1))) :=
    LinearMap.congr_fun hΔ (x.coeff (k - 1))
  rw [h1, h2]

end LaurentBVDiff

section LaurentModuleBVDiff
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The `LaurentSeries R`-linear BV differential `d + ħ Δ` on `HahnModule ℤ R V`. -/
noncomputable def laurentModuleBVDiff (d Δ : V →ₗ[R] V) :
    HahnModule ℤ R V →ₗ[LaurentSeries R] HahnModule ℤ R V :=
  hahnModuleMap d + hahnModuleShift 1 ∘ₗ hahnModuleMap Δ

/-- Definitional unfolding of `Superalgebra.laurentModuleBVDiff`. -/
theorem laurentModuleBVDiff_def (d Δ : V →ₗ[R] V) :
    laurentModuleBVDiff d Δ = hahnModuleMap d + hahnModuleShift 1 ∘ₗ hahnModuleMap Δ := rfl

@[simp, grind =] theorem of_symm_laurentModuleBVDiff (d Δ : V →ₗ[R] V) (y : HahnModule ℤ R V) :
    (HahnModule.of R).symm (laurentModuleBVDiff d Δ y) =
      laurentBVDiff d Δ ((HahnModule.of R).symm y) := by
  simp [laurentModuleBVDiff, laurentBVDiff_def, of_symm_single_one_smul]

end LaurentModuleBVDiff

/-! ### Exact `ħ⁻¹`-homotopy retract and weight-zero quasi-isomorphism -/

section WeightHelper
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
variable (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]

@[simp, grind =] theorem dChWeight_zero (n : ℕ) : dChWeight 𝒲 (0 : V →ₗ[R] V) n = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp

/-- Whenever `d` preserves `𝒲 n`, `(𝒲 n).subtype` intertwines `dChWeight 𝒲 d n` with `d`. -/
theorem subtype_comp_dChWeight_of_mem {d : V →ₗ[R] V} {n : ℕ}
    (hd : ∀ {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n) :
    (𝒲 n).subtype ∘ₗ dChWeight 𝒲 d n = d ∘ₗ (𝒲 n).subtype :=
  LinearMap.ext fun x ↦ coe_dChWeight_of_mem 𝒲 (hd x.2)

/-- Whenever `d` preserves every weight piece `𝒲 n`, `weightZeroProj 𝒲` intertwines `d` with
`dChWeight 𝒲 d 0`. -/
theorem weightZeroProj_comp_of_mem {d : V →ₗ[R] V}
    (hd : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n) :
    weightZeroProj 𝒲 ∘ₗ d = dChWeight 𝒲 d 0 ∘ₗ weightZeroProj 𝒲 :=
  DirectSum.decompose_lhom_ext 𝒲 fun n ↦ LinearMap.ext fun x ↦ by
    cases n with
    | zero =>
      apply Subtype.ext
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        weightZeroProj_of_mem_zero 𝒲 (hd 0 x.2), weightZeroProj_coe 𝒲 x,
        coe_dChWeight_of_mem 𝒲 (hd 0 x.2)]
    | succ m =>
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        weightZeroProj_of_mem_succ 𝒲 m (hd (m + 1) x.2),
        weightZeroProj_of_mem_succ 𝒲 m x.2, map_zero]

end WeightHelper

section WeightLaurentBVSq
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]

/-- Inclusion `hahnMap (𝒲 n).subtype` intertwines the weight-`n` Laurent BV differential with
`laurentBVDiff d Δ`. -/
theorem hahnMap_subtype_intertwine_laurentBVDiff (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (n : ℕ) (hd_mem : ∀ {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n) :
    hahnMap (𝒲 n).subtype ∘ₗ laurentBVDiff (dChWeight 𝒲 d n) (dChWeight 𝒲 Δ n) =
      laurentBVDiff d Δ ∘ₗ hahnMap (𝒲 n).subtype :=
  hahnMap_intertwine_laurentBVDiff (𝒲 n).subtype
    (subtype_comp_dChWeight_of_mem 𝒲 hd_mem) (subtype_comp_dChWeight 𝒲 Δ Q₀ n)

/-- Projection `hahnMap (weightZeroProj 𝒲)` intertwines `laurentBVDiff d Δ` with the weight-`0`
Laurent BV differential. -/
theorem hahnMap_weightZeroProj_intertwine_laurentBVDiff (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n) :
    hahnMap (weightZeroProj 𝒲) ∘ₗ laurentBVDiff d Δ =
      laurentBVDiff (dChWeight 𝒲 d 0) (dChWeight 𝒲 Δ 0) ∘ₗ hahnMap (weightZeroProj 𝒲) :=
  hahnMap_intertwine_laurentBVDiff (weightZeroProj 𝒲)
    (weightZeroProj_comp_of_mem 𝒲 hd_mem) (weightZeroProj_comp_dCh 𝒲 Δ Q₀)

/-- **Square-Zero Theorem for Weight-Restricted Laurent BV Complexes**: if `(Δ, Q₀)` is a conformal
homotopy pair on `(V, 𝒲)` and `d` preserves `𝒲 n` with `d² = 0` and `d Δ + Δ d = 0`, then
`laurentBVDiff (dChWeight 𝒲 d n) (dChWeight 𝒲 Δ n)` squares to zero on `HahnSeries ℤ (𝒲 n)`. -/
theorem laurentBVDiff_dChWeight_sq (d Δ Q₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 Δ Q₀]
    (n : ℕ) (hd_mem : ∀ {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n) (hd_sq : d ∘ₗ d = 0)
    (h_anticomm_d_Δ : d ∘ₗ Δ + Δ ∘ₗ d = 0) :
    laurentBVDiff (dChWeight 𝒲 d n) (dChWeight 𝒲 Δ n) ∘ₗ
      laurentBVDiff (dChWeight 𝒲 d n) (dChWeight 𝒲 Δ n) = 0 := by
  refine laurentBVDiff_sq ?_ (dChWeight_comp_self 𝒲 Δ Q₀ n) ?_
  · refine LinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero,
      coe_dChWeight_of_mem 𝒲 (hd_mem (dChWeight 𝒲 d n x).2), coe_dChWeight_of_mem 𝒲 (hd_mem x.2)]
    exact LinearMap.congr_fun hd_sq (x : V)
  · refine LinearMap.ext fun x ↦ Subtype.ext ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_add,
      Submodule.coe_zero, coe_dChWeight_of_mem 𝒲 (hd_mem (dChWeight 𝒲 Δ n x).2),
      coe_dChWeight_of_isConformalHomotopyPair 𝒲 Δ Q₀ n, coe_dChWeight_of_mem 𝒲 (hd_mem x.2)]
    exact LinearMap.congr_fun h_anticomm_d_Δ (x : V)

end WeightLaurentBVSq

section LaurentBVQuasiIso
variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
variable (𝒲 : ℕ → Submodule R V) [DirectSum.Decomposition 𝒲]

/-- The formal Laurent `ħ⁻¹`-contracting homotopy `ħ⁻¹ msvHomotopy 𝒲 Q₀` on `HahnSeries ℤ V`. -/
def laurentBVHomotopy (Q₀ : V →ₗ[R] V) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V :=
  hahnShift (-1) ∘ₗ hahnMap (msvHomotopy 𝒲 Q₀)

/-- Definitional unfolding of `Superalgebra.laurentBVHomotopy`. -/
theorem laurentBVHomotopy_def (Q₀ : V →ₗ[R] V) :
    laurentBVHomotopy 𝒲 Q₀ = hahnShift (-1) ∘ₗ hahnMap (msvHomotopy 𝒲 Q₀) := rfl

@[simp, grind =] theorem coeff_laurentBVHomotopy (Q₀ : V →ₗ[R] V) (x : HahnSeries ℤ V) (k : ℤ) :
    (laurentBVHomotopy 𝒲 Q₀ x).coeff k = msvHomotopy 𝒲 Q₀ (x.coeff (k + 1)) := by
  simp [laurentBVHomotopy, sub_neg_eq_add]

/-- Any weight-preserving operator `d` anticommuting with `Q₀` anticommutes with
`msvHomotopy 𝒲 Q₀`. -/
theorem d_comp_msvHomotopy_add (d Q₀ : V →ₗ[R] V)
    (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    d ∘ₗ msvHomotopy 𝒲 Q₀ + msvHomotopy 𝒲 Q₀ ∘ₗ d = 0 :=
  DirectSum.decompose_lhom_ext 𝒲 fun n ↦ LinearMap.ext fun x ↦ by
    cases n with
    | zero => simp [msvHomotopy_of_mem_zero 𝒲 Q₀ (hd_mem 0 x.2)]
    | succ m =>
      have hdx : d x ∈ 𝒲 (m + 1) := hd_mem (m + 1) x.2
      have hanti : d (Q₀ x) + Q₀ (d x) = 0 := LinearMap.congr_fun h_anticomm_d_Q₀ (x : V)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.zero_apply, msvHomotopy_coe_succ 𝒲 Q₀ m x, msvHomotopy_of_mem_succ 𝒲 Q₀ m hdx,
        map_smul, ← smul_add, hanti, smul_zero]

/-- **Exact `ħ⁻¹`-Contracting Homotopy Identity**:
`laurentBVDiff d Δ ∘ₗ laurentBVHomotopy 𝒲 Q₀ + laurentBVHomotopy 𝒲 Q₀ ∘ₗ laurentBVDiff d Δ =
id - hahnMap (𝒲 0).subtype ∘ₗ hahnMap (weightZeroProj 𝒲)`. -/
theorem laurentBVDiff_comp_laurentBVHomotopy_add (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀]
    (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    laurentBVDiff d Δ ∘ₗ laurentBVHomotopy 𝒲 Q₀ +
      laurentBVHomotopy 𝒲 Q₀ ∘ₗ laurentBVDiff d Δ =
        LinearMap.id - hahnMap (𝒲 0).subtype ∘ₗ hahnMap (weightZeroProj 𝒲) := by
  ext x k
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    HahnSeries.coeff_add, HahnSeries.coeff_sub, coeff_laurentBVDiff, coeff_laurentBVHomotopy,
    coeff_hahnMap, sub_add_cancel, add_sub_cancel_right, map_add]
  have hdH := LinearMap.congr_fun (d_comp_msvHomotopy_add 𝒲 d Q₀ hd_mem h_anticomm_d_Q₀)
    (x.coeff (k + 1))
  have hΔH := LinearMap.congr_fun (dCh_comp_msvHomotopy_add 𝒲 Δ Q₀) (x.coeff k)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.zero_apply] at hdH hΔH
  calc
    (d (msvHomotopy 𝒲 Q₀ (x.coeff (k + 1))) + Δ (msvHomotopy 𝒲 Q₀ (x.coeff k))) +
        (msvHomotopy 𝒲 Q₀ (d (x.coeff (k + 1))) + msvHomotopy 𝒲 Q₀ (Δ (x.coeff k))) =
        (d (msvHomotopy 𝒲 Q₀ (x.coeff (k + 1))) + msvHomotopy 𝒲 Q₀ (d (x.coeff (k + 1)))) +
          (Δ (msvHomotopy 𝒲 Q₀ (x.coeff k)) + msvHomotopy 𝒲 Q₀ (Δ (x.coeff k))) := by abel
    _ = x.coeff k - (𝒲 0).subtype (weightZeroProj 𝒲 (x.coeff k)) := by rw [hdH, zero_add, hΔH]

/-- **Formal Laurent BV Weight-Zero Cohomology Isomorphism**: over any commutative `ℚ`-algebra `R`,
`hahnMap (𝒲 0).subtype` and `hahnMap (weightZeroProj 𝒲)` induce mutually inverse `R`-linear
isomorphisms between the weight-`0` and global formal Laurent BV cohomology modules. -/
def laurentBVCohomologyLinearEquiv (d Δ Q₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 Δ Q₀]
    (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    LinearMap.endCohomology (laurentBVDiff (dChWeight 𝒲 d 0) (dChWeight 𝒲 Δ 0)) ≃ₗ[R]
      LinearMap.endCohomology (laurentBVDiff d Δ) :=
  LinearMap.endCohomologyEquivOfRetract
    (hahnMap (𝒲 0).subtype) (hahnMap (weightZeroProj 𝒲)) (laurentBVHomotopy 𝒲 Q₀)
    (hahnMap_subtype_intertwine_laurentBVDiff 𝒲 d Δ Q₀ 0 (hd_mem 0))
    (hahnMap_weightZeroProj_intertwine_laurentBVDiff 𝒲 d Δ Q₀ hd_mem)
    (by rw [← hahnMap_comp, weightZeroProj_comp_subtype 𝒲, hahnMap_id])
    (laurentBVDiff_comp_laurentBVHomotopy_add 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀)

/-- Definitional unfolding of `Superalgebra.laurentBVCohomologyLinearEquiv`. -/
theorem laurentBVCohomologyLinearEquiv_def (d Δ Q₀ : V →ₗ[R] V) [IsConformalHomotopyPair 𝒲 Δ Q₀]
    (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    laurentBVCohomologyLinearEquiv 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀ =
      LinearMap.endCohomologyEquivOfRetract
        (hahnMap (𝒲 0).subtype) (hahnMap (weightZeroProj 𝒲)) (laurentBVHomotopy 𝒲 Q₀)
        (hahnMap_subtype_intertwine_laurentBVDiff 𝒲 d Δ Q₀ 0 (hd_mem 0))
        (hahnMap_weightZeroProj_intertwine_laurentBVDiff 𝒲 d Δ Q₀ hd_mem)
        (by rw [← hahnMap_comp, weightZeroProj_comp_subtype 𝒲, hahnMap_id])
        (laurentBVDiff_comp_laurentBVHomotopy_add 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀) := rfl

/-- Forward linear map of `laurentBVCohomologyLinearEquiv`, induced by `hahnMap (𝒲 0).subtype`. -/
theorem toLinearMap_laurentBVCohomologyLinearEquiv (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    (laurentBVCohomologyLinearEquiv 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀).toLinearMap =
      LinearMap.endCohomologyMap (hahnMap (𝒲 0).subtype)
        (hahnMap_subtype_intertwine_laurentBVDiff 𝒲 d Δ Q₀ 0 (hd_mem 0)) := rfl

/-- Inverse linear map of `laurentBVCohomologyLinearEquiv`, induced by
`hahnMap (weightZeroProj 𝒲)`. -/
theorem toLinearMap_laurentBVCohomologyLinearEquiv_symm (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    (laurentBVCohomologyLinearEquiv 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀).symm.toLinearMap =
      LinearMap.endCohomologyMap (hahnMap (weightZeroProj 𝒲))
        (hahnMap_weightZeroProj_intertwine_laurentBVDiff 𝒲 d Δ Q₀ hd_mem) := rfl

@[simp, grind =] theorem laurentBVCohomologyLinearEquiv_mk (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0)
    (z : LinearMap.ker (laurentBVDiff (dChWeight 𝒲 d 0) (dChWeight 𝒲 Δ 0))) :
    laurentBVCohomologyLinearEquiv 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨hahnMap (𝒲 0).subtype (z : HahnSeries ℤ (𝒲 0)),
          LinearMap.map_mem_ker_of_comp_eq (hahnMap (𝒲 0).subtype)
            (hahnMap_subtype_intertwine_laurentBVDiff 𝒲 d Δ Q₀ 0 (hd_mem 0)) z.2⟩ := rfl

@[simp, grind =] theorem laurentBVCohomologyLinearEquiv_symm_mk (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) (w : LinearMap.ker (laurentBVDiff d Δ)) :
    (laurentBVCohomologyLinearEquiv 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀).symm
        (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨hahnMap (weightZeroProj 𝒲) (w : HahnSeries ℤ V),
          LinearMap.map_mem_ker_of_comp_eq (hahnMap (weightZeroProj 𝒲))
            (hahnMap_weightZeroProj_intertwine_laurentBVDiff 𝒲 d Δ Q₀ hd_mem) w.2⟩ := rfl

/-- The `LaurentSeries R`-linear `ħ⁻¹`-contracting homotopy on `HahnModule ℤ R V`. -/
noncomputable def laurentModuleBVHomotopy (Q₀ : V →ₗ[R] V) :
    HahnModule ℤ R V →ₗ[LaurentSeries R] HahnModule ℤ R V :=
  hahnModuleShift (-1) ∘ₗ hahnModuleMap (msvHomotopy 𝒲 Q₀)

@[simp, grind =] theorem of_symm_laurentModuleBVHomotopy (Q₀ : V →ₗ[R] V) (y : HahnModule ℤ R V) :
    (HahnModule.of R).symm (laurentModuleBVHomotopy 𝒲 Q₀ y) =
      laurentBVHomotopy 𝒲 Q₀ ((HahnModule.of R).symm y) := by
  simp [laurentModuleBVHomotopy, laurentBVHomotopy_def, of_symm_single_one_smul]

/-- Upgrade of `laurentBVCohomologyLinearEquiv` to a `LaurentSeries R`-linear cohomology
isomorphism on `HahnModule ℤ R V`. -/
noncomputable def laurentModuleBVCohomologyLinearEquiv (d Δ Q₀ : V →ₗ[R] V)
    [IsConformalHomotopyPair 𝒲 Δ Q₀] (hd_mem : ∀ (n : ℕ) {v : V}, v ∈ 𝒲 n → d v ∈ 𝒲 n)
    (h_anticomm_d_Q₀ : d ∘ₗ Q₀ + Q₀ ∘ₗ d = 0) :
    LinearMap.endCohomology (laurentModuleBVDiff (dChWeight 𝒲 d 0) (dChWeight 𝒲 Δ 0))
      ≃ₗ[LaurentSeries R] LinearMap.endCohomology (laurentModuleBVDiff d Δ) :=
  LinearMap.endCohomologyEquivOfRetract
    (hahnModuleMap (𝒲 0).subtype) (hahnModuleMap (weightZeroProj 𝒲)) (laurentModuleBVHomotopy 𝒲 Q₀)
    (LinearMap.ext fun y ↦ (HahnModule.of R).symm.injective <| by
      simpa only [LinearMap.comp_apply, of_symm_hahnModuleMap, of_symm_laurentModuleBVDiff] using
        LinearMap.congr_fun (hahnMap_subtype_intertwine_laurentBVDiff 𝒲 d Δ Q₀ 0 (hd_mem 0))
          ((HahnModule.of R).symm y))
    (LinearMap.ext fun y ↦ (HahnModule.of R).symm.injective <| by
      simpa only [LinearMap.comp_apply, of_symm_hahnModuleMap, of_symm_laurentModuleBVDiff] using
        LinearMap.congr_fun (hahnMap_weightZeroProj_intertwine_laurentBVDiff 𝒲 d Δ Q₀ hd_mem)
          ((HahnModule.of R).symm y))
    (by rw [← hahnModuleMap_comp, weightZeroProj_comp_subtype 𝒲, hahnModuleMap_id])
    (LinearMap.ext fun y ↦ (HahnModule.of R).symm.injective <| by
      simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, HahnModule.of_symm_add, HahnModule.of_symm_sub, of_symm_hahnModuleMap,
        of_symm_laurentModuleBVDiff, of_symm_laurentModuleBVHomotopy] using
        LinearMap.congr_fun
          (laurentBVDiff_comp_laurentBVHomotopy_add 𝒲 d Δ Q₀ hd_mem h_anticomm_d_Q₀)
          ((HahnModule.of R).symm y))

end LaurentBVQuasiIso

/-! ### Rational polynomial de Rham Laurent BV witness and sharpness check -/

section RatPolyDeRhamLaurentBV

/-- On weight `0` of `polyDeRhamGrading ℚ`, the restricted Laurent BV differential vanishes. -/
theorem laurentBVDiff_dChWeight_polyDeRham_zero :
    laurentBVDiff
      (dChWeight (polyDeRhamGrading ℚ) (0 : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) × (ℕ →₀ ℚ)) 0)
      (dChWeight (polyDeRhamGrading ℚ) (polyDeRhamD ℚ) 0) = 0 := by
  rw [dChWeight_zero, dChWeight_polyDeRham_zero, laurentBVDiff_zero_zero]

/-- Explicit `ℚ`-linear isomorphism identifying the formal Laurent BV cohomology
`endCohomology (laurentBVDiff 0 (polyDeRhamD ℚ))` on `HahnSeries ℤ ((ℕ →₀ ℚ) × (ℕ →₀ ℚ))` with
`LaurentSeries ℚ`. -/
noncomputable def polyDeRhamLaurentBVCohomologyEquiv :
    LinearMap.endCohomology
      (laurentBVDiff (0 : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) × (ℕ →₀ ℚ)) (polyDeRhamD ℚ))
      ≃ₗ[ℚ] LaurentSeries ℚ :=
  (laurentBVCohomologyLinearEquiv (polyDeRhamGrading ℚ) 0 (polyDeRhamD ℚ) (polyDeRhamG₀ ℚ)
      (fun n _ _ ↦ (polyDeRhamGrading ℚ n).zero_mem) (by simp)).symm.trans
    ((LinearMap.endCohomologyEquivOfEqZero laurentBVDiff_dChWeight_polyDeRham_zero).trans
      (hahnEquiv (polyDeRhamWeightZeroEquiv ℚ)))

/-- Definitional unfolding of `Superalgebra.polyDeRhamLaurentBVCohomologyEquiv`. -/
theorem polyDeRhamLaurentBVCohomologyEquiv_def :
    polyDeRhamLaurentBVCohomologyEquiv =
      (laurentBVCohomologyLinearEquiv (polyDeRhamGrading ℚ) 0 (polyDeRhamD ℚ) (polyDeRhamG₀ ℚ)
          (fun n _ _ ↦ (polyDeRhamGrading ℚ n).zero_mem) (by simp)).symm.trans
        ((LinearMap.endCohomologyEquivOfEqZero laurentBVDiff_dChWeight_polyDeRham_zero).trans
          (hahnEquiv (polyDeRhamWeightZeroEquiv ℚ))) := rfl

@[simp, grind =] theorem coeff_polyDeRhamLaurentBVCohomologyEquiv_mk
    (w : LinearMap.ker
      (laurentBVDiff (0 : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) × (ℕ →₀ ℚ)) (polyDeRhamD ℚ)))
    (k : ℤ) :
    (polyDeRhamLaurentBVCohomologyEquiv (Submodule.Quotient.mk w)).coeff k =
      (weightZeroProj (polyDeRhamGrading ℚ) ((w : HahnSeries ℤ _).coeff k)).1.1 0 := rfl

@[simp, grind =] theorem polyDeRhamLaurentBVCohomologyEquiv_symm_apply (f : LaurentSeries ℚ) :
    polyDeRhamLaurentBVCohomologyEquiv.symm f =
      Submodule.Quotient.mk
        ⟨hahnMap ((polyDeRhamGrading ℚ 0).subtype ∘ₗ (polyDeRhamWeightZeroEquiv ℚ).symm.toLinearMap)
            f,
          by
            rw [LinearMap.mem_ker]
            exact HahnSeries.ext (funext fun k ↦ by simp [coeff_laurentBVDiff])⟩ := by
  apply polyDeRhamLaurentBVCohomologyEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  rw [coeff_polyDeRhamLaurentBVCohomologyEquiv_mk]
  have hmem := single_inl_mem_polyDeRhamGrading ℚ 0 (f.coeff k)
  change f.coeff k =
    (weightZeroProj (polyDeRhamGrading ℚ) (Finsupp.single 0 (f.coeff k), 0)).1.1 0
  rw [weightZeroProj_of_mem_zero (polyDeRhamGrading ℚ) hmem]
  simp

/-- Nontriviality of `endCohomology (laurentBVDiff 0 (polyDeRhamD ℚ))`. -/
instance instNontrivialPolyDeRhamLaurentBVCohomology :
    Nontrivial
      (LinearMap.endCohomology
        (laurentBVDiff (0 : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) × (ℕ →₀ ℚ)) (polyDeRhamD ℚ))) :=
  polyDeRhamLaurentBVCohomologyEquiv.toEquiv.nontrivial

/-- Sharpness witness for `laurentBVDiff_sq`: although both `polyDeRhamG₀ ℚ` and `polyDeRhamD ℚ`
square to zero, `laurentBVDiff (polyDeRhamG₀ ℚ) (polyDeRhamD ℚ)` does not square to zero because
`d ∘ₗ Δ + Δ ∘ₗ d ≠ 0`. -/
theorem laurentBVDiff_polyDeRham_sq_ne_zero :
    laurentBVDiff (polyDeRhamG₀ ℚ) (polyDeRhamD ℚ) ∘ₗ
      laurentBVDiff (polyDeRhamG₀ ℚ) (polyDeRhamD ℚ) ≠ 0 := fun h ↦ by
  let x : HahnSeries ℤ ((ℕ →₀ ℚ) × (ℕ →₀ ℚ)) :=
    HahnSeries.single 0 (Finsupp.single 1 (1 : ℚ), (0 : ℕ →₀ ℚ))
  have hx := congrArg (fun s : HahnSeries ℤ ((ℕ →₀ ℚ) × (ℕ →₀ ℚ)) ↦ (s.coeff 1).1 1)
    (LinearMap.congr_fun h x)
  simp [x, coeff_laurentBVDiff] at hx

end RatPolyDeRhamLaurentBV

end Superalgebra
