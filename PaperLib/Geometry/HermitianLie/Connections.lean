module

public import PaperLib.Geometry.HermitianLie.Basic

/-!
# Hermitian Connections, Curvature, and Bismut Identities on Metric Lie Algebras

Algebraic Hermitian connection theory on real metric Lie algebras `(L, ⟪·, ·⟫_ℝ)` equipped with an
integrable orthogonal complex structure `J : LieAlgebra.HermitianStructure L`:

1. **Chern, Bismut, and `t`-Gauduchon connections and torsion**: `chernGamma`, `chernTorsion`,
   `bismutGamma`, `gauduchonGamma`, `gauduchonEta`, `canonicalZeta`, and `divD`, with unimodular
   identities `gauduchonEta_eq_divD` and `canonicalZeta_eq_neg_sum_structC`.
2. **Hermitian curvature, Chern curvature, Ricci tensors, and scalar curvatures**: `(1, 1)` and
   `(2, 0)` curvature components `connCurv11` and `connCurv20`, `chernCurv`, `chernCurv_20_eq_zero`,
   `chernRic1`, `chernRic2`, `chernRic3`, `chernScalar`, `alteredScalar`, and unimodular
   contraction identities including the sign theorem for symmetric and skew-symmetric `D`.
3. **Covariant derivatives of torsion, Bismut curvature, and fundamental Bismut identities**:
   `torsionCovDerivHol`, `torsionCovDerivAntihol`, `chernTorsionCovDerivAntihol_eq_chernCurv_sub`,
   `bismutCurv11`, `bismutCurv20`, `bismutRic11`, `bismutRic20`, `bismutScalar`, `sktTensor`,
   `bismutTorsionCovDerivHol_cyclic`, `bismutCurv20_eq`, `bismutCurv20_eq_zero_iff`,
   `bismutCurv11_sub_swap_eq`, and `isBKL_of_isBTP_and_isSKT`.
4. **Unitary transformation laws and frame-independent geometric predicates**: transformation laws
   under `e.rotate U` and frame-independent predicates `IsKahler`, `IsBalanced`, `IsPluriclosed`,
   `IsChernFlat`, `IsChernKahlerLike`, `IsBismutRicciFlat`, `IsBismutTorsionParallel`, and
   `IsBismutKahlerLike` on `J`, each with its single-frame equivalence `is*_iff_of_frame`.

## Main declarations

- `UnitaryFrame`: `chernGamma`, `chernTorsion`, `bismutGamma`, `gauduchonGamma`, `gauduchonEta`,
  `canonicalZeta`, `divD`, `connCurv11`, `connCurv20`, `chernCurv`, `chernCurv_20_eq_zero`,
  `chernRic1`, `chernRic2`, `chernRic3`, `chernScalar`, `alteredScalar`,
  `sum_structD_mul_star_swap_of_isUnimodular`, `chernScalar_of_structD_symm`,
  `chernScalar_of_structD_skew`, `torsionCovDerivHol`, `torsionCovDerivAntihol`,
  `chernTorsionCovDerivAntihol_eq_chernCurv_sub`, `bismutCurv11`, `bismutCurv20`, `bismutRic11`,
  `bismutRic20`, `bismutScalar`, `sktTensor`, `bismutTorsionCovDerivHol_cyclic`,
  `bismutCurv20_eq`, `bismutCurv20_eq_zero_iff`, `bismutCurv11_sub_swap_eq`,
  `isBKL_of_isBTP_and_isSKT`.
- `HermitianStructure`: `IsKahler`, `IsBalanced`, `IsPluriclosed`, `IsChernFlat`,
  `IsChernKahlerLike`, `IsBismutRicciFlat`, `IsBismutTorsionParallel`, `IsBismutKahlerLike`.
-/

@[expose] public section

noncomputable section

namespace LieAlgebra

namespace HermitianStructure

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
variable {J : HermitianStructure L} {n : ℕ}

namespace UnitaryFrame

/-! ### 1. Chern, Bismut, and `t`-Gauduchon Connections and Torsion -/

/-- The Chern connection coefficients `Γ^j_{ik} = D^j_{ik}` in a unitary frame `e`. -/
def chernGamma (e : J.UnitaryFrame n) (j i k : Fin n) : ℂ := e.structD j i k

theorem chernGamma_def (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.chernGamma j i k = e.structD j i k := rfl

/-- The Chern torsion components `T^j_{ik} = -C^j_{ik} - D^j_{ik} + D^j_{ki}` in a unitary
frame `e`. -/
def chernTorsion (e : J.UnitaryFrame n) (j i k : Fin n) : ℂ :=
  -e.structC j i k - e.structD j i k + e.structD j k i

theorem chernTorsion_def (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.chernTorsion j i k = -e.structC j i k - e.structD j i k + e.structD j k i := rfl

/-- Skew-symmetry of the Chern torsion in its lower indices: `T^j_{ik} = -T^j_{ki}`. -/
theorem chernTorsion_skew (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.chernTorsion j i k = -e.chernTorsion j k i := by
  rw [chernTorsion_def, chernTorsion_def, e.structC_skew j i k]; ring

@[simp, grind =]
theorem chernTorsion_self (e : J.UnitaryFrame n) (j i : Fin n) :
    e.chernTorsion j i i = 0 := by rw [chernTorsion_def, e.structC_self]; ring

/-- Unitary transformation law for `chernTorsion` under `e.rotate U`:
`T'^j_{ik} = ∑_{a, b, c} \overline{U_{ja}} U_{ib} U_{kc} T^a_{bc}`. -/
theorem chernTorsion_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (j i k : Fin n) : (e.rotate U).chernTorsion j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * e.chernTorsion a b c := by
  rw [chernTorsion_def, e.structC_rotate U j i k, e.structD_rotate U j i k,
    e.structD_rotate U j k i]
  have hC : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      U.1 i a * U.1 k c * star (U.1 j b) * e.structC b a c =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * e.structC a b c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hDt : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      star (U.1 j a) * U.1 i c * U.1 k b * e.structD a b c =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * e.structD a c b :=
    Finset.sum_congr rfl fun a _ ↦
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b c ↦ star (U.1 j a) * U.1 i c * U.1 k b * e.structD a b c)).trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hC, hDt]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [chernTorsion_def]; ring

/-- Vanishing of the Chern torsion is invariant under unitary frame rotations. -/
theorem chernTorsion_eq_zero_iff_rotate (e : J.UnitaryFrame n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (∀ j i k, (e.rotate U).chernTorsion j i k = 0) ↔ (∀ j i k, e.chernTorsion j i k = 0) := by
  have hfwd (f : J.UnitaryFrame n) (V : Matrix.unitaryGroup (Fin n) ℂ)
      (hf : ∀ j i k, f.chernTorsion j i k = 0) (j i k : Fin n) :
      (f.rotate V).chernTorsion j i k = 0 := by rw [f.chernTorsion_rotate V]; simp [hf]
  refine ⟨fun h j i k ↦ ?_, hfwd e U⟩
  have hback := hfwd (e.rotate U) U⁻¹ h j i k
  rwa [e.rotate_mul, inv_mul_cancel, e.rotate_one] at hback

/-- The Bismut (Strominger) connection coefficients `Γ^{b,j}_{ik} = Γ^j_{ik} + T^j_{ik}`. -/
def bismutGamma (e : J.UnitaryFrame n) (j i k : Fin n) : ℂ :=
  e.chernGamma j i k + e.chernTorsion j i k

theorem bismutGamma_def (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.bismutGamma j i k = e.chernGamma j i k + e.chernTorsion j i k := rfl

/-- Explicit structure-constant formula `Γ^{b,j}_{ik} = -C^j_{ik} + D^j_{ki}`. -/
theorem bismutGamma_eq (e : J.UnitaryFrame n) (j i k : Fin n) :
    e.bismutGamma j i k = -e.structC j i k + e.structD j k i := by
  rw [bismutGamma_def, chernGamma_def, chernTorsion_def]; ring

/-- The `t`-Gauduchon connection coefficients
`Γ^{(t),j}_{ik} = (1 - t / 2) D^j_{ik} + (t / 2) (-C^j_{ik} + D^j_{ki})` for `t : ℝ`. -/
def gauduchonGamma (e : J.UnitaryFrame n) (t : ℝ) (j i k : Fin n) : ℂ :=
  (1 - (t : ℂ) / 2) * e.structD j i k + ((t : ℂ) / 2) * (-e.structC j i k + e.structD j k i)

theorem gauduchonGamma_def (e : J.UnitaryFrame n) (t : ℝ) (j i k : Fin n) :
    e.gauduchonGamma t j i k = (1 - (t : ℂ) / 2) * e.structD j i k +
      ((t : ℂ) / 2) * (-e.structC j i k + e.structD j k i) := rfl

@[simp, grind =]
theorem gauduchonGamma_zero (e : J.UnitaryFrame n) : e.gauduchonGamma 0 = e.chernGamma := by
  funext j i k; rw [gauduchonGamma_def, chernGamma_def]; norm_num

@[simp, grind =]
theorem gauduchonGamma_two (e : J.UnitaryFrame n) : e.gauduchonGamma 2 = e.bismutGamma := by
  funext j i k; rw [gauduchonGamma_def, bismutGamma_eq]; norm_num

/-- Affine torsion-shift formula `Γ^{(t),j}_{ik} = Γ^j_{ik} + (t / 2) T^j_{ik}`. -/
theorem gauduchonGamma_eq_add_smul (e : J.UnitaryFrame n) (t : ℝ) (j i k : Fin n) :
    e.gauduchonGamma t j i k = e.chernGamma j i k + ((t : ℂ) / 2) * e.chernTorsion j i k := by
  rw [gauduchonGamma_def, chernGamma_def, chernTorsion_def]; ring

/-- Components `η_i = ∑_r T^r_{ri}` of the Gauduchon torsion `(1, 0)`-form in a unitary frame. -/
def gauduchonEta (e : J.UnitaryFrame n) (i : Fin n) : ℂ := ∑ r : Fin n, e.chernTorsion r r i

theorem gauduchonEta_def (e : J.UnitaryFrame n) (i : Fin n) :
    e.gauduchonEta i = ∑ r : Fin n, e.chernTorsion r r i := rfl

/-- Components `ζ_i = ∑_r D^r_{ri}` of the canonical `(1, 0)`-form in a unitary frame. -/
def canonicalZeta (e : J.UnitaryFrame n) (i : Fin n) : ℂ := ∑ r : Fin n, e.structD r r i

theorem canonicalZeta_def (e : J.UnitaryFrame n) (i : Fin n) :
    e.canonicalZeta i = ∑ r : Fin n, e.structD r r i := rfl

/-- Divergence components `δ_i = ∑_r D^r_{ir}` of `structD` in a unitary frame. -/
def divD (e : J.UnitaryFrame n) (i : Fin n) : ℂ := ∑ r : Fin n, e.structD r i r

theorem divD_def (e : J.UnitaryFrame n) (i : Fin n) :
    e.divD i = ∑ r : Fin n, e.structD r i r := rfl

/-- On a unimodular finite-dimensional Hermitian Lie algebra, `η_i = δ_i = ∑_r D^r_{ir}`. -/
theorem gauduchonEta_eq_divD [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (i : Fin n) : e.gauduchonEta i = e.divD i := by
  have hunim := (e.isUnimodular_iff_sum_structC_add_structD).mp ‹IsUnimodular ℝ L› i
  rw [gauduchonEta_def, divD_def]
  have hdecomp : ∑ r : Fin n, e.chernTorsion r r i =
      -(∑ r : Fin n, (e.structC r r i + e.structD r r i)) + ∑ r : Fin n, e.structD r i r := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [chernTorsion_def]; ring
  rw [hdecomp, hunim, neg_zero, zero_add]

/-- On a unimodular finite-dimensional Hermitian Lie algebra, `ζ_i = -∑_r C^r_{ri}`. -/
theorem canonicalZeta_eq_neg_sum_structC [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (i : Fin n) : e.canonicalZeta i = -∑ r : Fin n, e.structC r r i := by
  have hunim := (e.isUnimodular_iff_sum_structC_add_structD).mp ‹IsUnimodular ℝ L› i
  rw [canonicalZeta_def]; rw [Finset.sum_add_distrib] at hunim; linear_combination hunim

/-! ### 2. General Hermitian Connection Curvature, Chern Curvature, Riccis, and Scalars -/

/-- The `(1, 1)`-curvature components `R̃_{i j̄ k l̄}` of a Hermitian connection `Γ`. -/
def connCurv11 (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ) (i j k l : Fin n) : ℂ :=
  ∑ r : Fin n, (Γ r k i * star (Γ r l j) - Γ l r i * star (Γ k r j) -
    e.structD j r i * star (Γ k l r) - star (e.structD i r j) * Γ l k r)

theorem connCurv11_def (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ) (i j k l : Fin n) :
    e.connCurv11 Γ i j k l = ∑ r : Fin n, (Γ r k i * star (Γ r l j) - Γ l r i * star (Γ k r j) -
      e.structD j r i * star (Γ k l r) - star (e.structD i r j) * Γ l k r) := rfl

/-- The `(2, 0)`-curvature components `R̃_{i j k l̄}` of a Hermitian connection `Γ`. -/
def connCurv20 (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ) (i j k l : Fin n) : ℂ :=
  ∑ r : Fin n, (Γ r k j * Γ l r i - Γ r k i * Γ l r j - e.structC r i j * Γ l k r)

theorem connCurv20_def (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ) (i j k l : Fin n) :
    e.connCurv20 Γ i j k l =
      ∑ r : Fin n, (Γ r k j * Γ l r i - Γ r k i * Γ l r j - e.structC r i j * Γ l k r) := rfl

/-- Hermitian conjugation symmetry of `connCurv11`: `\overline{R̃_{i j̄ k l̄}} = R̃_{j ī l k̄}`. -/
theorem connCurv11_conj_symm (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (i j k l : Fin n) : star (e.connCurv11 Γ i j k l) = e.connCurv11 Γ j i l k := by
  rw [connCurv11_def, connCurv11_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_sub, star_mul, star_star]; ring

/-- Skew-symmetry of `connCurv20` in its first two indices: `R̃_{i j k l̄} = -R̃_{j i k l̄}`. -/
theorem connCurv20_skew (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (i j k l : Fin n) : e.connCurv20 Γ i j k l = -e.connCurv20 Γ j i k l := by
  rw [connCurv20_def, connCurv20_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [e.structC_skew r i j]; ring

/-- The `(1, 1)`-Chern curvature components `R_{i j̄ k l̄}` in a unitary frame `e`. -/
def chernCurv (e : J.UnitaryFrame n) (i j k l : Fin n) : ℂ := e.connCurv11 e.chernGamma i j k l

theorem chernCurv_def (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.chernCurv i j k l = e.connCurv11 e.chernGamma i j k l := rfl

/-- The `(2, 0)`-part of the Chern curvature vanishes identically. -/
@[simp, grind =]
theorem chernCurv_20_eq_zero (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.connCurv20 e.chernGamma i j k l = 0 := by
  rw [connCurv20_def]
  have hneg : ∑ r : Fin n, (e.chernGamma r k j * e.chernGamma l r i -
      e.chernGamma r k i * e.chernGamma l r j - e.structC r i j * e.chernGamma l k r) =
      -∑ r : Fin n, (e.structC r i j * e.structD l k r +
        e.structD l r j * e.structD r k i - e.structD l r i * e.structD r k j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [chernGamma_def]; ring
  rw [hneg, e.bianchi_CD l i j k, neg_zero]

/-- Conjugation symmetry of the Chern curvature: `\overline{R_{i j̄ k l̄}} = R_{j ī l k̄}`. -/
theorem chernCurv_conj_symm (e : J.UnitaryFrame n) (i j k l : Fin n) :
    star (e.chernCurv i j k l) = e.chernCurv j i l k :=
  e.connCurv11_conj_symm e.chernGamma i j k l

/-- First Chern Ricci tensor `Ric^{(1)}_{i j̄} = ∑_r R_{i j̄ r r̄}`. -/
def chernRic1 (e : J.UnitaryFrame n) (i j : Fin n) : ℂ := ∑ r : Fin n, e.chernCurv i j r r

theorem chernRic1_def (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic1 i j = ∑ r : Fin n, e.chernCurv i j r r := rfl

/-- Second Chern Ricci tensor `Ric^{(2)}_{i j̄} = ∑_r R_{r r̄ i j̄}`. -/
def chernRic2 (e : J.UnitaryFrame n) (i j : Fin n) : ℂ := ∑ r : Fin n, e.chernCurv r r i j

theorem chernRic2_def (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic2 i j = ∑ r : Fin n, e.chernCurv r r i j := rfl

/-- Third Chern Ricci tensor `Ric^{(3)}_{i j̄} = ∑_r R_{r j̄ i r̄}`. -/
def chernRic3 (e : J.UnitaryFrame n) (i j : Fin n) : ℂ := ∑ r : Fin n, e.chernCurv r j i r

theorem chernRic3_def (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic3 i j = ∑ r : Fin n, e.chernCurv r j i r := rfl

/-- Chern scalar curvature `s = ∑_i Ric^{(1)}_{i ī}`. -/
def chernScalar (e : J.UnitaryFrame n) : ℂ := ∑ i : Fin n, e.chernRic1 i i

theorem chernScalar_def (e : J.UnitaryFrame n) : e.chernScalar = ∑ i : Fin n, e.chernRic1 i i := rfl

/-- Altered Chern scalar curvature `ŝ = ∑_i Ric^{(3)}_{i ī}`. -/
def alteredScalar (e : J.UnitaryFrame n) : ℂ := ∑ i : Fin n, e.chernRic3 i i

theorem alteredScalar_def (e : J.UnitaryFrame n) :
    e.alteredScalar = ∑ i : Fin n, e.chernRic3 i i := rfl

private theorem sum_comm_sub_eq_zero (f : Fin n → Fin n → ℂ) :
    (∑ x : Fin n, ∑ r : Fin n, f x r) - (∑ x : Fin n, ∑ r : Fin n, f r x) = 0 := by
  rw [Finset.sum_comm, sub_self]

private theorem sum_comm_mul_sub_eq_zero (f g : Fin n → Fin n → ℂ) :
    (∑ x : Fin n, ∑ r : Fin n, f x r * g x r) - (∑ x : Fin n, ∑ r : Fin n, g r x * f r x) = 0 := by
  rw [Finset.sum_comm (f := fun x r ↦ f x r * g x r)]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Structure-constant formula for the first Chern Ricci tensor:
`Ric^{(1)}_{i j̄} = -∑_r (ζ_r \overline{D^i_{rj}} + \overline{ζ_r} D^j_{ri})`. -/
theorem chernRic1_eq (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic1 i j = -∑ r : Fin n, (e.canonicalZeta r * star (e.structD i r j) +
      star (e.canonicalZeta r) * e.structD j r i) := by
  simp only [chernRic1_def, chernCurv_def, connCurv11_def, chernGamma_def, Finset.sum_sub_distrib]
  rw [sum_comm_sub_eq_zero (fun x r ↦ e.structD r x i * star (e.structD r x j)), zero_sub]
  have h1 : ∑ x : Fin n, ∑ r : Fin n, e.structD j r i * star (e.structD x x r) =
      ∑ r : Fin n, star (e.canonicalZeta r) * e.structD j r i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [canonicalZeta_def, star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ x : Fin n, ∑ r : Fin n, star (e.structD i r j) * e.structD x x r =
      ∑ r : Fin n, e.canonicalZeta r * star (e.structD i r j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [canonicalZeta_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2, Finset.sum_add_distrib]; ring

/-- Structure-constant formula for the second Chern Ricci tensor:
`Ric^{(2)}_{i j̄} = ∑_{r,s} (D^r_{is} \overline{D^r_{js}} - D^j_{rs} \overline{D^i_{rs}})
  - ∑_r (δ_r \overline{D^i_{jr}} + \overline{δ_r} D^j_{ir})`. -/
theorem chernRic2_eq (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic2 i j = ∑ r : Fin n, ∑ s : Fin n, (e.structD r i s * star (e.structD r j s) -
      e.structD j r s * star (e.structD i r s)) -
      ∑ r : Fin n, (e.divD r * star (e.structD i j r) + star (e.divD r) * e.structD j i r) := by
  simp only [chernRic2_def, chernCurv_def, connCurv11_def, chernGamma_def, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n, ∑ r : Fin n, e.structD x r x * star (e.structD i j r) =
      ∑ r : Fin n, e.divD r * star (e.structD i j r) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [divD_def, Finset.sum_mul]
  have h2 : ∑ x : Fin n, ∑ r : Fin n, star (e.structD x r x) * e.structD j i r =
      ∑ r : Fin n, star (e.divD r) * e.structD j i r := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [divD_def, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x r ↦ e.structD r i x * star (e.structD r j x)),
    Finset.sum_comm (f := fun x r ↦ e.structD j r x * star (e.structD i r x)),
    h1, h2, Finset.sum_add_distrib]; ring

/-- Unimodular formula for the second Chern Ricci tensor in terms of `gauduchonEta`. -/
theorem chernRic2_eq_of_isUnimodular [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic2 i j = ∑ r : Fin n, ∑ s : Fin n, (e.structD r i s * star (e.structD r j s) -
      e.structD j r s * star (e.structD i r s)) -
      ∑ r : Fin n, (e.gauduchonEta r * star (e.structD i j r) +
        star (e.gauduchonEta r) * e.structD j i r) := by
  rw [e.chernRic2_eq]; simp_rw [e.gauduchonEta_eq_divD]

/-- Structure-constant formula for the third Chern Ricci tensor:
`Ric^{(3)}_{i j̄} = -(∑_{r,s} D^j_{rs} \overline{D^i_{sr}}) - ∑_r δ_r \overline{D^i_{rj}}`. -/
theorem chernRic3_eq (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic3 i j = -(∑ r : Fin n, ∑ s : Fin n, e.structD j r s * star (e.structD i s r)) -
      ∑ r : Fin n, e.divD r * star (e.structD i r j) := by
  simp only [chernRic3_def, chernCurv_def, connCurv11_def, chernGamma_def, Finset.sum_sub_distrib]
  have h0 := sum_comm_mul_sub_eq_zero (fun x r ↦ e.structD r i x)
    (fun x r ↦ star (e.structD r x j))
  have h1 : ∑ x : Fin n, ∑ r : Fin n, e.structD x r x * star (e.structD i r j) =
      ∑ r : Fin n, e.divD r * star (e.structD i r j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [divD_def, Finset.sum_mul]
  have h2 : ∑ x : Fin n, ∑ r : Fin n, e.structD j r x * star (e.structD i x r) =
      ∑ r : Fin n, ∑ s : Fin n, e.structD j r s * star (e.structD i s r) := Finset.sum_comm
  linear_combination h0 - h1 - h2

/-- Unimodular formula for the third Chern Ricci tensor in terms of `gauduchonEta`. -/
theorem chernRic3_eq_of_isUnimodular [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (i j : Fin n) :
    e.chernRic3 i j = -(∑ r : Fin n, ∑ s : Fin n, e.structD j r s * star (e.structD i s r)) -
      ∑ r : Fin n, e.gauduchonEta r * star (e.structD i r j) := by
  rw [e.chernRic3_eq]; simp_rw [e.gauduchonEta_eq_divD]

/-- The Chern scalar curvature equals the trace of the second Chern Ricci tensor:
`s = ∑_i Ric^{(2)}_{i ī}`. -/
theorem chernScalar_eq_sum_chernRic2 (e : J.UnitaryFrame n) :
    e.chernScalar = ∑ i : Fin n, e.chernRic2 i i := by
  simp only [chernScalar_def, chernRic1_def, chernRic2_def]; exact Finset.sum_comm

/-- Structure-constant formula `s = -∑_i (ζ_i \overline{δ_i} + \overline{ζ_i} δ_i)`. -/
theorem chernScalar_eq_neg_sum_zeta_divD (e : J.UnitaryFrame n) :
    e.chernScalar = -∑ i : Fin n, (e.canonicalZeta i * star (e.divD i) +
      star (e.canonicalZeta i) * e.divD i) := by
  rw [chernScalar_def]; simp_rw [e.chernRic1_eq]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum, ← divD_def]

/-- Unimodular formula `s = -∑_i (ζ_i \overline{η_i} + \overline{ζ_i} η_i)`. -/
theorem chernScalar_eq_neg_sum_zeta_eta_of_isUnimodular [FiniteDimensional ℝ L]
    [IsUnimodular ℝ L] (e : J.UnitaryFrame n) :
    e.chernScalar = -∑ i : Fin n, (e.canonicalZeta i * star (e.gauduchonEta i) +
      star (e.canonicalZeta i) * e.gauduchonEta i) := by
  rw [e.chernScalar_eq_neg_sum_zeta_divD]; simp_rw [e.gauduchonEta_eq_divD]

/-- Structure-constant formula for `alteredScalar`:
`ŝ = -(∑_{r,s,t} D^t_{rs} \overline{D^t_{sr}}) - ∑_r δ_r \overline{δ_r}`. -/
theorem alteredScalar_eq (e : J.UnitaryFrame n) :
    e.alteredScalar =
      -(∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, e.structD t r s * star (e.structD t s r)) -
        ∑ r : Fin n, e.divD r * star (e.divD r) := by
  rw [alteredScalar_def]; simp_rw [e.chernRic3_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 : ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n, e.structD t r s * star (e.structD t s r) =
      ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, e.structD t r s * star (e.structD t s r) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h2 : ∑ t : Fin n, ∑ r : Fin n, e.divD r * star (e.structD t r t) =
      ∑ r : Fin n, e.divD r * star (e.divD r) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← star_sum, ← divD_def]
  rw [h1, h2]

/-- Unimodular formula for the altered Chern scalar curvature in terms of `gauduchonEta`. -/
theorem alteredScalar_eq_of_isUnimodular [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) :
    e.alteredScalar =
      -(∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, e.structD t r s * star (e.structD t s r)) -
        ∑ r : Fin n, e.gauduchonEta r * star (e.gauduchonEta r) := by
  rw [e.alteredScalar_eq]; simp_rw [e.gauduchonEta_eq_divD]

/-- Unimodular contraction of `bianchi_CDbar`:
`∑_{r,s} D^j_{rs} \overline{D^i_{sr}} = ∑_r (ζ_r \overline{D^i_{rj}} + \overline{ζ_r} D^j_{ri})`. -/
theorem sum_structD_mul_star_swap_of_isUnimodular [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (i j : Fin n) :
    ∑ r : Fin n, ∑ s : Fin n, e.structD j r s * star (e.structD i s r) =
      ∑ r : Fin n, (e.canonicalZeta r * star (e.structD i r j) +
        star (e.canonicalZeta r) * e.structD j r i) := by
  have hsum :
      ∑ s : Fin n, ∑ r : Fin n, (e.structC r i s * star (e.structD r s j) -
        star (e.structD s r j) * e.structC s i r + star (e.structD i r j) * e.structC s s r +
        e.structD j r s * star (e.structD i s r) - e.structD j r i * star (e.structD s s r)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ e.bianchi_CDbar j i s s
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hcancel := sum_comm_mul_sub_eq_zero (fun s r ↦ e.structC r i s)
    (fun s r ↦ star (e.structD r s j))
  have hC : ∑ s : Fin n, ∑ r : Fin n, star (e.structD i r j) * e.structC s s r =
      -∑ r : Fin n, e.canonicalZeta r * star (e.structD i r j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]
    linear_combination star (e.structD i r j) * e.canonicalZeta_eq_neg_sum_structC r
  have hD : ∑ s : Fin n, ∑ r : Fin n, e.structD j r i * star (e.structD s s r) =
      ∑ r : Fin n, star (e.canonicalZeta r) * e.structD j r i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, ← star_sum, ← canonicalZeta_def, mul_comm]
  have hswap : ∑ s : Fin n, ∑ r : Fin n, e.structD j r s * star (e.structD i s r) =
      ∑ r : Fin n, ∑ s : Fin n, e.structD j r s * star (e.structD i s r) := Finset.sum_comm
  rw [Finset.sum_add_distrib]; linear_combination hsum - hcancel - hC + hD - hswap

/-- On a unimodular finite-dimensional Hermitian Lie algebra,
`s = -∑_{r,s,t} D^t_{rs} \overline{D^t_{sr}}`. -/
theorem chernScalar_eq_neg_sum_D_swap [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) :
    e.chernScalar =
      -∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, e.structD t r s * star (e.structD t s r) := by
  rw [chernScalar_def]; simp_rw [e.chernRic1_eq, ← e.sum_structD_mul_star_swap_of_isUnimodular]
  rw [Finset.sum_neg_distrib]
  have h1 : ∑ t : Fin n, ∑ r : Fin n, ∑ s : Fin n, e.structD t r s * star (e.structD t s r) =
      ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, e.structD t r s * star (e.structD t s r) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [h1]

/-- On a unimodular finite-dimensional Hermitian Lie algebra, `ŝ = s - ∑_r η_r \overline{η_r}`. -/
theorem alteredScalar_eq_chernScalar_sub_eta_norm_sq [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) :
    e.alteredScalar = e.chernScalar - ∑ r : Fin n, e.gauduchonEta r * star (e.gauduchonEta r) := by
  rw [e.alteredScalar_eq_of_isUnimodular, e.chernScalar_eq_neg_sum_D_swap]

private theorem complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem triple_sum_norm_sq_eq_zero_iff (f : Fin n → Fin n → Fin n → ℂ) :
    (∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, ‖f t r s‖ ^ 2) = 0 ↔ ∀ j i k, f j i k = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h j i k ↦ ?_, fun h _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]⟩
  have hr := h i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hr
  have hs := hr k (Finset.mem_univ k)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hs j (Finset.mem_univ j)))

/-- On a unimodular Hermitian Lie algebra with symmetric `structD` (`D^j_{ik} = D^j_{ki}`),
`s = -∑_{r,s,t} ‖D^t_{rs}‖²`. -/
theorem chernScalar_of_structD_symm [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (hsym : ∀ j i k, e.structD j i k = e.structD j k i) :
    e.chernScalar = -∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, ((‖e.structD t r s‖ ^ 2 : ℝ) : ℂ) := by
  rw [e.chernScalar_eq_neg_sum_D_swap]; congr 1
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun t _ ↦ by rw [hsym t s r, complex_mul_star_eq_norm_sq]

/-- Nonpositivity of `(e.chernScalar).re` when `structD` is symmetric and `L` is unimodular. -/
theorem chernScalar_re_nonpos_of_structD_symm [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (hsym : ∀ j i k, e.structD j i k = e.structD j k i) :
    (e.chernScalar).re ≤ 0 := by
  rw [e.chernScalar_of_structD_symm hsym, Complex.neg_re]
  simp only [Complex.re_sum, Complex.ofReal_re, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When `structD` is symmetric and `L` is unimodular, `(e.chernScalar).re = 0 ↔ structD = 0`. -/
theorem chernScalar_re_eq_zero_iff_of_structD_symm [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (hsym : ∀ j i k, e.structD j i k = e.structD j k i) :
    (e.chernScalar).re = 0 ↔ ∀ j i k, e.structD j i k = 0 := by
  rw [e.chernScalar_of_structD_symm hsym, Complex.neg_re, neg_eq_zero]
  simp only [Complex.re_sum, Complex.ofReal_re]; exact triple_sum_norm_sq_eq_zero_iff e.structD

/-- On a unimodular Hermitian Lie algebra with skew-symmetric `structD` (`D^j_{ik} = -D^j_{ki}`),
`s = ∑_{r,s,t} ‖D^t_{rs}‖²`. -/
theorem chernScalar_of_structD_skew [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (hskew : ∀ j i k, e.structD j i k = -e.structD j k i) :
    e.chernScalar = ∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n, ((‖e.structD t r s‖ ^ 2 : ℝ) : ℂ) := by
  rw [e.chernScalar_eq_neg_sum_D_swap]; simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun t _ ↦ by
      rw [hskew t s r, star_neg, mul_neg, neg_neg, complex_mul_star_eq_norm_sq]

/-- Nonnegativity of `(e.chernScalar).re` when `structD` is skew-symmetric and `L` is unimodular. -/
theorem chernScalar_re_nonneg_of_structD_skew [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (hskew : ∀ j i k, e.structD j i k = -e.structD j k i) :
    0 ≤ (e.chernScalar).re := by
  rw [e.chernScalar_of_structD_skew hskew]; simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- When `structD` is skew-symmetric and `L` is unimodular,
`(e.chernScalar).re = 0 ↔ structD = 0`. -/
theorem chernScalar_re_eq_zero_iff_of_structD_skew [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) (hskew : ∀ j i k, e.structD j i k = -e.structD j k i) :
    (e.chernScalar).re = 0 ↔ ∀ j i k, e.structD j i k = 0 := by
  rw [e.chernScalar_of_structD_skew hskew]; simp only [Complex.re_sum, Complex.ofReal_re]
  exact triple_sum_norm_sq_eq_zero_iff e.structD

/-! ### 3. Covariant Derivatives of Torsion, Bismut Curvature, and Fundamental Bismut Identities -/

/-- Holomorphic covariant derivative `(∇̃_{e_l} T)^j_{ik}` of the Chern torsion under `Γ`. -/
def torsionCovDerivHol (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (j i k l : Fin n) : ℂ :=
  ∑ r : Fin n, (-e.chernTorsion j r k * Γ r i l - e.chernTorsion j i r * Γ r k l +
    e.chernTorsion r i k * Γ j r l)

theorem torsionCovDerivHol_def (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (j i k l : Fin n) : e.torsionCovDerivHol Γ j i k l =
      ∑ r : Fin n, (-e.chernTorsion j r k * Γ r i l - e.chernTorsion j i r * Γ r k l +
        e.chernTorsion r i k * Γ j r l) := rfl

/-- Antiholomorphic covariant derivative `(∇̃_{ē_l} T)^j_{ik}` of the Chern torsion under `Γ`. -/
def torsionCovDerivAntihol (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (j i k l : Fin n) : ℂ :=
  ∑ r : Fin n, (e.chernTorsion j r k * star (Γ i r l) + e.chernTorsion j i r * star (Γ k r l) -
    e.chernTorsion r i k * star (Γ r j l))

theorem torsionCovDerivAntihol_def (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (j i k l : Fin n) : e.torsionCovDerivAntihol Γ j i k l =
      ∑ r : Fin n, (e.chernTorsion j r k * star (Γ i r l) + e.chernTorsion j i r * star (Γ k r l) -
        e.chernTorsion r i k * star (Γ r j l)) := rfl

/-- Skew-symmetry of `torsionCovDerivHol` in `(i, k)`. -/
theorem torsionCovDerivHol_skew (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (j i k l : Fin n) : e.torsionCovDerivHol Γ j i k l = -e.torsionCovDerivHol Γ j k i l := by
  rw [torsionCovDerivHol_def, torsionCovDerivHol_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [e.chernTorsion_skew j r k, e.chernTorsion_skew j i r, e.chernTorsion_skew r i k]; ring

/-- Skew-symmetry of `torsionCovDerivAntihol` in `(i, k)`. -/
theorem torsionCovDerivAntihol_skew (e : J.UnitaryFrame n) (Γ : Fin n → Fin n → Fin n → ℂ)
    (j i k l : Fin n) :
    e.torsionCovDerivAntihol Γ j i k l = -e.torsionCovDerivAntihol Γ j k i l := by
  rw [torsionCovDerivAntihol_def, torsionCovDerivAntihol_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [e.chernTorsion_skew j r k, e.chernTorsion_skew j i r, e.chernTorsion_skew r i k]; ring

/-- **Chern first Bianchi identity**: `(∇_{ē_j} T)^l_{ik} = R_{k j̄ i l̄} - R_{i j̄ k l̄}`. -/
theorem chernTorsionCovDerivAntihol_eq_chernCurv_sub (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.torsionCovDerivAntihol e.chernGamma l i k j = e.chernCurv k j i l - e.chernCurv i j k l := by
  apply sub_eq_zero.mp
  rw [torsionCovDerivAntihol_def, chernCurv_def, chernCurv_def, connCurv11_def, connCurv11_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← e.bianchi_CDbar j i k l]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [chernGamma_def, chernTorsion_def]; rw [e.structC_skew l r k]; ring

/-- The `(1, 1)`-Bismut curvature components `R^b_{i j̄ k l̄}` in a unitary frame `e`. -/
def bismutCurv11 (e : J.UnitaryFrame n) (i j k l : Fin n) : ℂ :=
  e.connCurv11 e.bismutGamma i j k l

theorem bismutCurv11_def (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.bismutCurv11 i j k l = e.connCurv11 e.bismutGamma i j k l := rfl

/-- The `(2, 0)`-Bismut curvature components `R^b_{i j k l̄}` in a unitary frame `e`. -/
def bismutCurv20 (e : J.UnitaryFrame n) (i j k l : Fin n) : ℂ :=
  e.connCurv20 e.bismutGamma i j k l

theorem bismutCurv20_def (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.bismutCurv20 i j k l = e.connCurv20 e.bismutGamma i j k l := rfl

/-- The `(1, 1)`-component of the first Bismut Ricci tensor `Ric^b_{i j̄} = ∑_r R^b_{i j̄ r r̄}`. -/
def bismutRic11 (e : J.UnitaryFrame n) (i j : Fin n) : ℂ := ∑ r : Fin n, e.bismutCurv11 i j r r

theorem bismutRic11_def (e : J.UnitaryFrame n) (i j : Fin n) :
    e.bismutRic11 i j = ∑ r : Fin n, e.bismutCurv11 i j r r := rfl

/-- The `(2, 0)`-component of the first Bismut Ricci tensor `Ric^b_{ij} = ∑_r R^b_{i j r r̄}`. -/
def bismutRic20 (e : J.UnitaryFrame n) (i j : Fin n) : ℂ := ∑ r : Fin n, e.bismutCurv20 i j r r

theorem bismutRic20_def (e : J.UnitaryFrame n) (i j : Fin n) :
    e.bismutRic20 i j = ∑ r : Fin n, e.bismutCurv20 i j r r := rfl

/-- Bismut scalar curvature `s^b = ∑_i Ric^b_{i ī}`. -/
def bismutScalar (e : J.UnitaryFrame n) : ℂ := ∑ i : Fin n, e.bismutRic11 i i

theorem bismutScalar_def (e : J.UnitaryFrame n) :
    e.bismutScalar = ∑ i : Fin n, e.bismutRic11 i i := rfl

/-- Conjugation symmetry of `(1, 1)`-Bismut curvature:
`\overline{R^b_{i j̄ k l̄}} = R^b_{j ī l k̄}`. -/
theorem bismutCurv11_conj_symm (e : J.UnitaryFrame n) (i j k l : Fin n) :
    star (e.bismutCurv11 i j k l) = e.bismutCurv11 j i l k :=
  e.connCurv11_conj_symm e.bismutGamma i j k l

/-- Structure-constant formula for the `(1, 1)`-Bismut Ricci tensor:
`Ric^b_{i j̄} = Ric^{(1)}_{i j̄} - ∑_r (η_r \overline{D^i_{rj}} + \overline{η_r} D^j_{ri})`. -/
theorem bismutRic11_eq (e : J.UnitaryFrame n) (i j : Fin n) :
    e.bismutRic11 i j = e.chernRic1 i j -
      ∑ r : Fin n, (e.gauduchonEta r * star (e.structD i r j) +
        star (e.gauduchonEta r) * e.structD j r i) := by
  simp only [bismutRic11_def, bismutCurv11_def, connCurv11_def, Finset.sum_sub_distrib]
  rw [sum_comm_sub_eq_zero (fun x r ↦ e.bismutGamma r x i * star (e.bismutGamma r x j)), zero_sub]
  have htr (s : Fin n) : ∑ x : Fin n, e.bismutGamma x x s =
      e.canonicalZeta s + e.gauduchonEta s := by
    simp only [bismutGamma_def, chernGamma_def, Finset.sum_add_distrib, canonicalZeta_def,
      gauduchonEta_def]
  have h1 : ∑ x : Fin n, ∑ r : Fin n, e.structD j r i * star (e.bismutGamma x x r) =
      ∑ r : Fin n, star (e.canonicalZeta r + e.gauduchonEta r) * e.structD j r i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, ← star_sum, htr r, mul_comm]
  have h2 : ∑ x : Fin n, ∑ r : Fin n, star (e.structD i r j) * e.bismutGamma x x r =
      ∑ r : Fin n, (e.canonicalZeta r + e.gauduchonEta r) * star (e.structD i r j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum, htr r, mul_comm]
  rw [h1, h2, e.chernRic1_eq]; simp only [star_add, add_mul, Finset.sum_add_distrib]; ring

/-- Structure-constant formula for `(2, 0)`-Bismut Ricci: `Ric^b_{ij} = -∑_r C^r_{ij} η_r`. -/
theorem bismutRic20_eq (e : J.UnitaryFrame n) (i j : Fin n) :
    e.bismutRic20 i j = -∑ r : Fin n, e.structC r i j * e.gauduchonEta r := by
  simp only [bismutRic20_def, bismutCurv20_def, connCurv20_def, Finset.sum_sub_distrib]
  have hcancel := sum_comm_mul_sub_eq_zero (fun x r ↦ e.bismutGamma r x j)
    (fun x r ↦ e.bismutGamma x r i)
  have hCzeta : ∑ r : Fin n, e.structC r i j * e.canonicalZeta r = 0 := by
    have hsum :
        ∑ x : Fin n, ∑ r : Fin n, (e.structC r i j * e.structD x x r +
          e.structD x r j * e.structD r x i - e.structD x r i * e.structD r x j) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ e.bianchi_CD x i j x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    have hDc := sum_comm_mul_sub_eq_zero (fun x r ↦ e.structD x r j) (fun x r ↦ e.structD r x i)
    have hterm : ∑ x : Fin n, ∑ r : Fin n, e.structC r i j * e.structD x x r =
        ∑ r : Fin n, e.structC r i j * e.canonicalZeta r := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, canonicalZeta_def]
    linear_combination hsum - hDc - hterm
  have htrace : ∑ x : Fin n, ∑ r : Fin n, e.structC r i j * e.bismutGamma x x r =
      ∑ r : Fin n, e.structC r i j * (e.canonicalZeta r + e.gauduchonEta r) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    simp only [bismutGamma_def, chernGamma_def, Finset.sum_add_distrib, canonicalZeta_def,
      gauduchonEta_def]
  rw [hcancel, zero_sub, htrace]; simp only [mul_add, Finset.sum_add_distrib, hCzeta, zero_add]

/-- Relation `s^b = s - ∑_r (η_r \overline{δ_r} + \overline{η_r} δ_r)`. -/
theorem bismutScalar_eq (e : J.UnitaryFrame n) :
    e.bismutScalar = e.chernScalar -
      ∑ r : Fin n, (e.gauduchonEta r * star (e.divD r) + star (e.gauduchonEta r) * e.divD r) := by
  rw [bismutScalar_def]; simp_rw [e.bismutRic11_eq]
  rw [Finset.sum_sub_distrib, ← chernScalar_def]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum, ← divD_def]

/-- On a unimodular finite-dimensional Hermitian Lie algebra,
`s^b = s - 2 ∑_r η_r \overline{η_r}`. -/
theorem bismutScalar_eq_of_isUnimodular [FiniteDimensional ℝ L] [IsUnimodular ℝ L]
    (e : J.UnitaryFrame n) :
    e.bismutScalar =
      e.chernScalar - 2 * ∑ r : Fin n, e.gauduchonEta r * star (e.gauduchonEta r) := by
  rw [e.bismutScalar_eq]; simp_rw [← e.gauduchonEta_eq_divD]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The pluriclosed (SKT) tensor components encoding `i ∂∂̄ω` in a unitary frame `e`:
`∑_r (-T^r_{ik} \overline{C^r_{jl}} - T^j_{ir} \overline{D^k_{rl}} + T^j_{kr} \overline{D^i_{rl}}
  + T^l_{ir} \overline{D^k_{rj}} - T^l_{kr} \overline{D^i_{rj}})`. -/
def sktTensor (e : J.UnitaryFrame n) (i k j l : Fin n) : ℂ :=
  ∑ r : Fin n, (-e.chernTorsion r i k * star (e.structC r j l) -
    e.chernTorsion j i r * star (e.structD k r l) + e.chernTorsion j k r * star (e.structD i r l) +
    e.chernTorsion l i r * star (e.structD k r j) - e.chernTorsion l k r * star (e.structD i r j))

theorem sktTensor_def (e : J.UnitaryFrame n) (i k j l : Fin n) :
    e.sktTensor i k j l = ∑ r : Fin n, (-e.chernTorsion r i k * star (e.structC r j l) -
      e.chernTorsion j i r * star (e.structD k r l) +
      e.chernTorsion j k r * star (e.structD i r l) +
      e.chernTorsion l i r * star (e.structD k r j) -
      e.chernTorsion l k r * star (e.structD i r j)) := rfl

/-- Skew-symmetry of `sktTensor` in its first pair of indices `(i, k)`. -/
theorem sktTensor_skew_left (e : J.UnitaryFrame n) (i k j l : Fin n) :
    e.sktTensor i k j l = -e.sktTensor k i j l := by
  rw [sktTensor_def, sktTensor_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [e.chernTorsion_skew r i k]; ring

@[simp, grind =]
theorem sktTensor_self_left (e : J.UnitaryFrame n) (i j l : Fin n) : e.sktTensor i i j l = 0 := by
  have h2 : (2 : ℂ) * e.sktTensor i i j l = 0 := by
    linear_combination e.sktTensor_skew_left i i j l
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Skew-symmetry of `sktTensor` in its second pair of indices `(j, l)`. -/
theorem sktTensor_skew_right (e : J.UnitaryFrame n) (i k j l : Fin n) :
    e.sktTensor i k j l = -e.sktTensor i k l j := by
  rw [sktTensor_def, sktTensor_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [e.structC_skew r j l, star_neg]; ring

@[simp, grind =]
theorem sktTensor_self_right (e : J.UnitaryFrame n) (i k j : Fin n) : e.sktTensor i k j j = 0 := by
  have h2 : (2 : ℂ) * e.sktTensor i k j j = 0 := by
    linear_combination e.sktTensor_skew_right i k j j
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Conjugation symmetry of the pluriclosed tensor:
`\overline{\mathrm{SKT}_{ikjl}} = \mathrm{SKT}_{jlik}`. -/
theorem sktTensor_conj_symm (e : J.UnitaryFrame n) (i k j l : Fin n) :
    star (e.sktTensor i k j l) = e.sktTensor j l i k := by
  have haux (a b c d : Fin n) : e.sktTensor a b c d - star (e.sktTensor c d a b) = 0 := by
    have hb3 := congrArg star (e.bianchi_CDbar a c d b)
    have hb4 := congrArg star (e.bianchi_CDbar b c d a)
    rw [star_zero] at hb3 hb4
    have hcomb :
        (∑ r : Fin n, (e.structC r a b * star (e.structD r d c) -
          star (e.structD b r c) * e.structC d a r + star (e.structD a r c) * e.structC d b r +
          e.structD c r b * star (e.structD a d r) - e.structD c r a * star (e.structD b d r))) -
        (∑ r : Fin n, (e.structC r a b * star (e.structD r c d) -
          star (e.structD b r d) * e.structC c a r + star (e.structD a r d) * e.structC c b r +
          e.structD d r b * star (e.structD a c r) - e.structD d r a * star (e.structD b c r))) -
        star (∑ r : Fin n, (e.structC r c d * star (e.structD r b a) -
          star (e.structD d r a) * e.structC b c r + star (e.structD c r a) * e.structC b d r +
          e.structD a r d * star (e.structD c b r) - e.structD a r c * star (e.structD d b r))) +
        star (∑ r : Fin n, (e.structC r c d * star (e.structD r a b) -
          star (e.structD d r b) * e.structC a c r + star (e.structD c r b) * e.structC a d r +
          e.structD b r d * star (e.structD c a r) - e.structD b r c * star (e.structD d a r))) =
        0 := by rw [e.bianchi_CDbar c a b d, e.bianchi_CDbar d a b c, hb3, hb4]; ring
    rw [← hcomb, sktTensor_def, sktTensor_def, star_sum, star_sum, star_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [chernTorsion_def, star_add, star_sub, star_neg, star_mul, star_star]
    rw [e.structC_skew b c r, e.structC_skew b d r, e.structC_skew a c r, e.structC_skew a d r]
    simp only [star_neg]; ring
  exact (sub_eq_zero.mp (haux j l i k)).symm

private theorem cyclic_torsion_bianchi (e : J.UnitaryFrame n) (i j k l : Fin n) :
    ∑ r : Fin n, (e.chernTorsion l i r * e.structC r j k +
      e.chernTorsion l j r * e.structC r k i + e.chernTorsion l k r * e.structC r i j +
      e.chernTorsion r i j * e.structD l r k + e.chernTorsion r j k * e.structD l r i +
      e.chernTorsion r k i * e.structD l r j) = 0 := by
  have hcomb :
      (∑ r : Fin n, (e.structC r i j * e.structC l r k + e.structC r j k * e.structC l r i +
        e.structC r k i * e.structC l r j)) -
      (∑ r : Fin n, (e.structC r j k * e.structD l i r + e.structD l r k * e.structD r i j -
        e.structD l r j * e.structD r i k)) -
      (∑ r : Fin n, (e.structC r k i * e.structD l j r + e.structD l r i * e.structD r j k -
        e.structD l r k * e.structD r j i)) -
      (∑ r : Fin n, (e.structC r i j * e.structD l k r + e.structD l r j * e.structD r k i -
        e.structD l r i * e.structD r k j)) = 0 := by
    rw [e.bianchi_CC i j k l, e.bianchi_CD l j k i, e.bianchi_CD l k i j, e.bianchi_CD l i j k]
    ring
  rw [← hcomb]; simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [chernTorsion_def]
  rw [e.structC_skew l i r, e.structC_skew l j r, e.structC_skew l k r]; ring

/-- **Fundamental Bismut cyclic torsion identity**:
`(∇^b_{e_k} T)^l_{ij} + (∇^b_{e_i} T)^l_{jk} + (∇^b_{e_j} T)^l_{ki}
  + 2 ∑_r (T^r_{ij} T^l_{kr} + T^r_{jk} T^l_{ir} + T^r_{ki} T^l_{jr}) = 0`. -/
theorem bismutTorsionCovDerivHol_cyclic (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.torsionCovDerivHol e.bismutGamma l i j k + e.torsionCovDerivHol e.bismutGamma l j k i +
      e.torsionCovDerivHol e.bismutGamma l k i j +
      2 * ∑ r : Fin n, (e.chernTorsion r i j * e.chernTorsion l k r +
        e.chernTorsion r j k * e.chernTorsion l i r +
        e.chernTorsion r k i * e.chernTorsion l j r) = 0 := by
  rw [← e.cyclic_torsion_bianchi i j k l]
  simp only [torsionCovDerivHol_def, bismutGamma_def, chernGamma_def, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hC (a b : Fin n) : e.structC r a b =
      -e.chernTorsion r a b - e.structD r a b + e.structD r b a := by rw [chernTorsion_def]; ring
  rw [hC j k, hC k i, hC i j, e.chernTorsion_skew l r j, e.chernTorsion_skew l r k,
    e.chernTorsion_skew l r i, e.chernTorsion_skew r i k, e.chernTorsion_skew r j i,
    e.chernTorsion_skew r k j]; ring

/-- **Fundamental `(2, 0)`-Bismut curvature identity**:
`R^b_{ijk l̄} = (∇^b_{e_k} T)^l_{ij}
  + ∑_r (T^r_{ij} T^l_{kr} + T^r_{jk} T^l_{ir} + T^r_{ki} T^l_{jr})`. -/
theorem bismutCurv20_eq (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.bismutCurv20 i j k l = e.torsionCovDerivHol e.bismutGamma l i j k +
      ∑ r : Fin n, (e.chernTorsion r i j * e.chernTorsion l k r +
        e.chernTorsion r j k * e.chernTorsion l i r +
        e.chernTorsion r k i * e.chernTorsion l j r) := by
  apply sub_eq_zero.mp
  have hcomb : e.connCurv20 e.chernGamma i j k l -
      ∑ r : Fin n, (e.chernTorsion l i r * e.structC r j k +
        e.chernTorsion l j r * e.structC r k i + e.chernTorsion l k r * e.structC r i j +
        e.chernTorsion r i j * e.structD l r k + e.chernTorsion r j k * e.structD l r i +
        e.chernTorsion r k i * e.structD l r j) = 0 := by
    rw [e.chernCurv_20_eq_zero i j k l, e.cyclic_torsion_bianchi i j k l, sub_self]
  rw [← hcomb]
  simp only [bismutCurv20_def, connCurv20_def, torsionCovDerivHol_def, bismutGamma_def,
    chernGamma_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hC (a b : Fin n) : e.structC r a b =
      -e.chernTorsion r a b - e.structD r a b + e.structD r b a := by rw [chernTorsion_def]; ring
  rw [hC j k, hC k i, e.chernTorsion_skew l r i, e.chernTorsion_skew l r j,
    e.chernTorsion_skew l r k, e.chernTorsion_skew r k j, e.chernTorsion_skew r i k]; ring

/-- Algebraic expression of `2 R^b_{ijk l̄}` purely in terms of `∇^b T`:
`2 R^b_{ijk l̄} = -(∇^b_{e_i} T)^l_{jk} + (∇^b_{e_j} T)^l_{ik} + (∇^b_{e_k} T)^l_{ij}`. -/
theorem two_mul_bismutCurv20_eq (e : J.UnitaryFrame n) (i j k l : Fin n) :
    2 * e.bismutCurv20 i j k l = -e.torsionCovDerivHol e.bismutGamma l j k i +
      e.torsionCovDerivHol e.bismutGamma l i k j +
      e.torsionCovDerivHol e.bismutGamma l i j k := by
  linear_combination 2 * e.bismutCurv20_eq i j k l + e.bismutTorsionCovDerivHol_cyclic i j k l -
    e.torsionCovDerivHol_skew e.bismutGamma l k i j

/-- Vanishing of the `(2, 0)`-Bismut curvature is equivalent to holomorphic parallelism of the
Chern torsion under the Bismut connection:
`(∀ i j k l, R^b_{ijk l̄} = 0) ↔ (∀ i j k l, (∇^b_{e_k} T)^l_{ij} = 0)`. -/
theorem bismutCurv20_eq_zero_iff (e : J.UnitaryFrame n) :
    (∀ i j k l, e.bismutCurv20 i j k l = 0) ↔
      (∀ i j k l, e.torsionCovDerivHol e.bismutGamma l i j k = 0) := by
  refine ⟨fun hR i j k l ↦ ?_, fun hT i j k l ↦ ?_⟩
  · have h2 := e.bismutCurv20_eq j k i l; have h3 := e.bismutCurv20_eq k i j l
    have hcyc := e.bismutTorsionCovDerivHol_cyclic i j k l
    rw [hR j k i l] at h2; rw [hR k i j l] at h3
    have hs1 : ∑ r : Fin n, (e.chernTorsion r j k * e.chernTorsion l i r +
          e.chernTorsion r k i * e.chernTorsion l j r +
          e.chernTorsion r i j * e.chernTorsion l k r) =
        ∑ r : Fin n, (e.chernTorsion r i j * e.chernTorsion l k r +
          e.chernTorsion r j k * e.chernTorsion l i r +
          e.chernTorsion r k i * e.chernTorsion l j r) := Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 : ∑ r : Fin n, (e.chernTorsion r k i * e.chernTorsion l j r +
          e.chernTorsion r i j * e.chernTorsion l k r +
          e.chernTorsion r j k * e.chernTorsion l i r) =
        ∑ r : Fin n, (e.chernTorsion r i j * e.chernTorsion l k r +
          e.chernTorsion r j k * e.chernTorsion l i r +
          e.chernTorsion r k i * e.chernTorsion l j r) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs1] at h2; rw [hs2] at h3; linear_combination hcyc + h2 + h3
  · have h2 := e.two_mul_bismutCurv20_eq i j k l
    rw [hT j k i l, hT i k j l, hT i j k l] at h2
    have h2' : (2 : ℂ) * e.bismutCurv20 i j k l = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h2').resolve_left two_ne_zero

/-- **Fundamental `(1, 1)`-Bismut pair-swap identity**:
`R^b_{i j̄ k l̄} - R^b_{k j̄ i l̄} = (∇^b_{ē_j} T)^l_{ik} + \mathrm{SKT}_{ikjl}`. -/
theorem bismutCurv11_sub_swap_eq (e : J.UnitaryFrame n) (i j k l : Fin n) :
    e.bismutCurv11 i j k l - e.bismutCurv11 k j i l =
      e.torsionCovDerivAntihol e.bismutGamma l i k j + e.sktTensor i k j l := by
  have hchern := e.chernTorsionCovDerivAntihol_eq_chernCurv_sub i j k l
  rw [← e.sktTensor_conj_symm j l i k]; apply sub_eq_zero.mp
  have hgoal :
      (e.bismutCurv11 i j k l - e.bismutCurv11 k j i l) -
        (e.torsionCovDerivAntihol e.bismutGamma l i k j + star (e.sktTensor j l i k)) =
      (e.bismutCurv11 i j k l - e.bismutCurv11 k j i l) -
        (e.chernCurv i j k l - e.chernCurv k j i l) -
        (e.torsionCovDerivAntihol e.bismutGamma l i k j + star (e.sktTensor j l i k)) -
        e.torsionCovDerivAntihol e.chernGamma l i k j := by linear_combination hchern
  rw [hgoal]
  simp only [bismutCurv11_def, chernCurv_def, connCurv11_def, torsionCovDerivAntihol_def,
    bismutGamma_def, chernGamma_def, sktTensor_def, star_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hC : e.structC r i k = -e.chernTorsion r i k - e.structD r i k + e.structD r k i := by
    rw [chernTorsion_def]; ring
  simp only [star_add, star_sub, star_neg, star_mul, star_star]
  rw [e.chernTorsion_skew r k i, e.chernTorsion_skew l r i, e.chernTorsion_skew l k r,
    e.chernTorsion_skew r j l, e.chernTorsion_skew i j r, e.chernTorsion_skew k j r, hC]
  simp only [star_neg]; ring

/-- In any unitary frame, Bismut torsion-parallel (`∇^b T = 0`) together with pluriclosed
(`sktTensor = 0`) implies Bismut Kähler-like (`R^b_{ijk l̄} = 0` and
`R^b_{i j̄ k l̄} = R^b_{k j̄ i l̄}`). -/
theorem isBKL_of_isBTP_and_isSKT (e : J.UnitaryFrame n)
    (hhol : ∀ j i k l, e.torsionCovDerivHol e.bismutGamma j i k l = 0)
    (hantihol : ∀ j i k l, e.torsionCovDerivAntihol e.bismutGamma j i k l = 0)
    (hskt : ∀ i k j l, e.sktTensor i k j l = 0) :
    (∀ i j k l, e.bismutCurv20 i j k l = 0) ∧
      (∀ i j k l, e.bismutCurv11 i j k l = e.bismutCurv11 k j i l) := by
  refine ⟨e.bismutCurv20_eq_zero_iff.mpr fun i j k l ↦ hhol l i j k, fun i j k l ↦ ?_⟩
  have h := e.bismutCurv11_sub_swap_eq i j k l
  rw [hantihol l i k j, hskt i k j l, add_zero] at h; exact sub_eq_zero.mp h

/-! ### 4. Unitary Transformation Laws -/

section UnitaryTransformations

private theorem sum_star_mul_unitary (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    ∑ r : Fin n, star (U.1 r a) * U.1 r b = if a = b then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) (Matrix.mem_unitaryGroup_iff'.mp U.2)

private theorem sum_unitary_mul_star (U : Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n) :
    ∑ r : Fin n, U.1 r a * star (U.1 r b) = if a = b then 1 else 0 := by
  have hcomm : ∑ r : Fin n, U.1 r a * star (U.1 r b) = ∑ r : Fin n, star (U.1 r b) * U.1 r a :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, sum_star_mul_unitary U b a]; by_cases hab : a = b <;> simp [hab, eq_comm]

private theorem sum4_swap13 {m : ℕ} (f g : Fin m → Fin m → Fin m → Fin m → ℂ)
    (hfg : ∀ a b c d, f c b a d = g a b c d) :
    ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, g a b c d := by
  trans ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, ∑ d : Fin m, f a b c d
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun d _ ↦ hfg c b a d

private theorem sum4_relabel (p0 p1 p2 p3 : Fin 4) (hinj : Function.Injective ![p0, p1, p2, p3])
    (f g : Fin n → Fin n → Fin n → Fin n → ℂ)
    (h : ∀ v : Fin 4 → Fin n, f (v p0) (v p1) (v p2) (v p3) = g (v 0) (v 1) (v 2) (v 3)) :
    ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ t : Fin n, f x y z t =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, g a b c d := by
  let σ := Equiv.ofBijective ![p0, p1, p2, p3] (Finite.injective_iff_bijective.mp hinj)
  let e4 : (Fin 4 → Fin n) ≃ (Fin n × Fin n) × (Fin n × Fin n) :=
    { toFun v := ((v 0, v 1), (v 2, v 3)), invFun q := ![q.1.1, q.1.2, q.2.1, q.2.2],
      left_inv v := by ext m; fin_cases m <;> rfl, right_inv _ := rfl }
  have hconv (F : Fin n → Fin n → Fin n → Fin n → ℂ) :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, F a b c d =
        ∑ v : Fin 4 → Fin n, F (v 0) (v 1) (v 2) (v 3) := by
    rw [← Fintype.sum_prod_type' (f := fun a b ↦ ∑ c : Fin n, ∑ d : Fin n, F a b c d)]
    simp_rw [← Fintype.sum_prod_type' (f := fun c d ↦ F _ _ c d)]
    exact ((Fintype.sum_prod_type' fun q r : Fin n × Fin n ↦ F q.1 q.2 r.1 r.2).symm).trans
      (Fintype.sum_equiv e4.symm _ _ fun _ ↦ rfl)
  rw [hconv f, hconv g]
  let π : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun v := v ∘ σ, invFun v := v ∘ σ.symm,
      left_inv v := by ext m; simp, right_inv v := by ext m; simp }
  exact (Fintype.sum_equiv π _ _ fun v ↦ (h v).symm).symm

private def IsTensor12Rotate (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A A' : Fin n → Fin n → Fin n → ℂ) : Prop :=
  ∀ j i k, A' j i k = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    star (U.1 j a) * U.1 i b * U.1 k c * A a b c

private theorem isTensor12Rotate_structC (e : J.UnitaryFrame n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    IsTensor12Rotate U e.structC (e.rotate U).structC := fun j i k ↦ by
  rw [e.structC_rotate U j i k, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem isTensor12Rotate_structD (e : J.UnitaryFrame n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    IsTensor12Rotate U e.structD (e.rotate U).structD := fun j i k ↦ by
  rw [e.structD_rotate U j i k]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem isTensor12Rotate_add {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' B B' : Fin n → Fin n → Fin n → ℂ}
    (hA : IsTensor12Rotate U A A') (hB : IsTensor12Rotate U B B') :
    IsTensor12Rotate U (fun j i k ↦ A j i k + B j i k) (fun j i k ↦ A' j i k + B' j i k) :=
  fun j i k ↦ by
    dsimp only; rw [hA j i k, hB j i k]; simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem isTensor12Rotate_smul {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (s : ℂ) (hA : IsTensor12Rotate U A A') :
    IsTensor12Rotate U (fun j i k ↦ s * A j i k) (fun j i k ↦ s * A' j i k) := fun j i k ↦ by
  dsimp only; rw [hA j i k, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem isTensor12Rotate_bismutGamma (e : J.UnitaryFrame n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    IsTensor12Rotate U e.bismutGamma (e.rotate U).bismutGamma :=
  isTensor12Rotate_add (isTensor12Rotate_structD e U) (e.chernTorsion_rotate U)

/-- Unitary transformation law for `bismutGamma` under `e.rotate U`. -/
theorem bismutGamma_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (j i k : Fin n) : (e.rotate U).bismutGamma j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * e.bismutGamma a b c :=
  isTensor12Rotate_bismutGamma e U j i k

/-- Unitary transformation law for `gauduchonGamma t` under `e.rotate U`. -/
theorem gauduchonGamma_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (t : ℝ) (j i k : Fin n) : (e.rotate U).gauduchonGamma t j i k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * e.gauduchonGamma t a b c := by
  have h := isTensor12Rotate_add (isTensor12Rotate_structD e U)
    (isTensor12Rotate_smul ((t : ℂ) / 2) (e.chernTorsion_rotate U)) j i k
  dsimp only at h; rw [(e.rotate U).gauduchonGamma_eq_add_smul, chernGamma_def, h]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [e.gauduchonGamma_eq_add_smul, chernGamma_def]

private theorem trace_first_second_rotate {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (i : Fin n) :
    ∑ r : Fin n, A' r r i = ∑ c : Fin n, U.1 i c * ∑ a : Fin n, A a a c := by
  have hr (r : Fin n) : A' r r i =
      ∑ a : Fin n, ∑ b : Fin n, (star (U.1 r a) * U.1 r b) * ∑ c : Fin n, U.1 i c * A a b c := by
    rw [hA r r i]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hr]; rw [Finset.sum_comm]
  trans ∑ a : Fin n, ∑ c : Fin n, U.1 i c * A a a c
  · refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
    have hb (b : Fin n) :
        ∑ r : Fin n, (star (U.1 r a) * U.1 r b) * ∑ c : Fin n, U.1 i c * A a b c =
          (if a = b then 1 else 0) * ∑ c : Fin n, U.1 i c * A a b c := by
      rw [← sum_star_mul_unitary U a b, Finset.sum_mul]
    simp_rw [hb]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Unitary transformation law `(e.rotate U).gauduchonEta i = ∑ c, U_{ic} η_c`. -/
theorem gauduchonEta_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i : Fin n) : (e.rotate U).gauduchonEta i = ∑ c : Fin n, U.1 i c * e.gauduchonEta c :=
  trace_first_second_rotate (e.chernTorsion_rotate U) i

/-- Unitary transformation law `(e.rotate U).canonicalZeta i = ∑ c, U_{ic} ζ_c`. -/
theorem canonicalZeta_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i : Fin n) : (e.rotate U).canonicalZeta i = ∑ c : Fin n, U.1 i c * e.canonicalZeta c :=
  trace_first_second_rotate (isTensor12Rotate_structD e U) i

private theorem sum_orthog_pair {K L' : Fin n → Fin n → ℂ}
    (hKL : ∀ p q, ∑ r : Fin n, K r p * L' r q = if p = q then 1 else 0) (f g : Fin n → ℂ) :
    ∑ r : Fin n, (∑ p : Fin n, K r p * f p) * (∑ q : Fin n, L' r q * g q) =
      ∑ p : Fin n, f p * g p := by
  have hr (r : Fin n) : (∑ p : Fin n, K r p * f p) * (∑ q : Fin n, L' r q * g q) =
      ∑ p : Fin n, ∑ q : Fin n, (K r p * L' r q) * (f p * g q) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hr]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
  have hq (q : Fin n) :
      ∑ r : Fin n, (K r p * L' r q) * (f p * g q) = (if p = q then 1 else 0) * (f p * g q) := by
    rw [← hKL p q, Finset.sum_mul]
  simp_rw [hq]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem sum_orthog_relabel {K L' : Fin n → Fin n → ℂ}
    (hKL : ∀ p q, ∑ r : Fin n, K r p * L' r q = if p = q then 1 else 0)
    (p0 p1 p2 p3 : Fin 4) (hinj : Function.Injective ![p0, p1, p2, p3])
    {X Y : Fin n → ℂ} (f1 f2 : Fin n → Fin n → Fin n → ℂ)
    (hX : ∀ r, X r = ∑ p : Fin n, K r p * ∑ x : Fin n, ∑ y : Fin n, f1 p x y)
    (hY : ∀ r, Y r = ∑ q : Fin n, L' r q * ∑ z : Fin n, ∑ t : Fin n, f2 q z t)
    (w : Fin n → Fin n → Fin n → Fin n → ℂ) (g : Fin n → Fin n → Fin n → Fin n → Fin n → ℂ)
    (hw : ∀ v : Fin 4 → Fin n, ∀ r, f1 r (v p0) (v p1) * f2 r (v p2) (v p3) =
      w (v 0) (v 1) (v 2) (v 3) * g (v 0) (v 1) (v 2) (v 3) r) :
    ∑ r : Fin n, X r * Y r =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        w a b c d * ∑ r : Fin n, g a b c d r := by
  simp_rw [hX, hY]
  rw [sum_orthog_pair hKL (fun p ↦ ∑ x : Fin n, ∑ y : Fin n, f1 p x y)
    (fun q ↦ ∑ z : Fin n, ∑ t : Fin n, f2 q z t)]
  have hp (p : Fin n) :
      (∑ x : Fin n, ∑ y : Fin n, f1 p x y) * (∑ z : Fin n, ∑ t : Fin n, f2 p z t) =
        ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ t : Fin n, f1 p x y * f2 p z t := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hp]
  have hcomm :
      ∑ p : Fin n, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ t : Fin n, f1 p x y * f2 p z t =
        ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ t : Fin n, ∑ p : Fin n, f1 p x y * f2 p z t := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm]; refine sum4_relabel p0 p1 p2 p3 hinj _ _ fun v ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ hw v r

private theorem f12_1 {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (r i k : Fin n) :
    A' r i k = ∑ p : Fin n, star (U.1 r p) *
      ∑ a : Fin n, ∑ c : Fin n, U.1 i a * U.1 k c * A p a c := by
  rw [hA r i k]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem f12_2 {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (j r k : Fin n) :
    A' j r k = ∑ p : Fin n, U.1 r p *
      ∑ a : Fin n, ∑ c : Fin n, star (U.1 j a) * U.1 k c * A a p c := by
  rw [hA j r k, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem f12_3 {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (j i r : Fin n) :
    A' j i r = ∑ p : Fin n, U.1 r p *
      ∑ a : Fin n, ∑ b : Fin n, star (U.1 j a) * U.1 i b * A a b p := by
  rw [hA j i r]
  trans ∑ a : Fin n, ∑ p : Fin n, ∑ b : Fin n, star (U.1 j a) * U.1 i b * U.1 r p * A a b p
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem fs12_1 {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (r i k : Fin n) :
    star (A' r i k) = ∑ p : Fin n, U.1 r p *
      ∑ a : Fin n, ∑ c : Fin n, star (U.1 i a) * star (U.1 k c) * star (A p a c) := by
  rw [f12_1 hA r i k, star_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_mul, star_star, mul_comm, star_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul]; ring

private theorem fs12_2 {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (j r k : Fin n) :
    star (A' j r k) = ∑ p : Fin n, star (U.1 r p) *
      ∑ a : Fin n, ∑ c : Fin n, U.1 j a * star (U.1 k c) * star (A a p c) := by
  rw [f12_2 hA j r k, star_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_mul, mul_comm, star_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul, star_star]; ring

private theorem fs12_3 {U : Matrix.unitaryGroup (Fin n) ℂ}
    {A A' : Fin n → Fin n → Fin n → ℂ} (hA : IsTensor12Rotate U A A') (j i r : Fin n) :
    star (A' j i r) = ∑ p : Fin n, star (U.1 r p) *
      ∑ a : Fin n, ∑ b : Fin n, U.1 j a * star (U.1 i b) * star (A a b p) := by
  rw [f12_3 hA j i r, star_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_mul, mul_comm, star_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [star_mul, star_star]; ring

private theorem connCurv11_rotate_aux (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    {Γ Γ' : Fin n → Fin n → Fin n → ℂ} (hΓ : IsTensor12Rotate U Γ Γ') (i j k l : Fin n) :
    (e.rotate U).connCurv11 Γ' i j k l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) * e.connCurv11 Γ a b c d := by
  have hD := isTensor12Rotate_structD e U
  let w (a b c d : Fin n) : ℂ := U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d)
  simp only [connCurv11_def, Finset.sum_sub_distrib]
  have h1 := sum_orthog_relabel (sum_star_mul_unitary U) 2 0 3 1 (by decide) _ _
    (fun r ↦ f12_1 hΓ r k i) (fun r ↦ fs12_1 hΓ r l j) w
    (fun a b c d r ↦ Γ r c a * star (Γ r d b)) fun _ _ ↦ by dsimp only [w]; ring
  have h2 := sum_orthog_relabel (sum_unitary_mul_star U) 3 0 2 1 (by decide) _ _
    (fun r ↦ f12_2 hΓ l r i) (fun r ↦ fs12_2 hΓ k r j) w
    (fun a b c d r ↦ Γ d r a * star (Γ c r b)) fun _ _ ↦ by dsimp only [w]; ring
  have h3 := sum_orthog_relabel (sum_unitary_mul_star U) 1 0 2 3 (by decide) _ _
    (fun r ↦ f12_2 hD j r i) (fun r ↦ fs12_3 hΓ k l r) w
    (fun a b c d r ↦ e.structD b r a * star (Γ c d r)) fun _ _ ↦ by dsimp only [w]; ring
  have h4 := sum_orthog_relabel (sum_star_mul_unitary U) 0 1 3 2 (by decide) _ _
    (fun r ↦ fs12_2 hD i r j) (fun r ↦ f12_3 hΓ l k r) w
    (fun a b c d r ↦ star (e.structD a r b) * Γ d c r) fun _ _ ↦ by dsimp only [w]; ring
  rw [h1, h2, h3, h4]; simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [w, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unitary transformation law for the Chern curvature `chernCurv`. -/
theorem chernCurv_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i j k l : Fin n) : (e.rotate U).chernCurv i j k l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) * e.chernCurv a b c d :=
  connCurv11_rotate_aux e U (isTensor12Rotate_structD e U) i j k l

/-- Unitary transformation law for the `(1, 1)`-Bismut curvature `bismutCurv11`. -/
theorem bismutCurv11_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i j k l : Fin n) : (e.rotate U).bismutCurv11 i j k l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) * e.bismutCurv11 a b c d :=
  connCurv11_rotate_aux e U (isTensor12Rotate_bismutGamma e U) i j k l

/-- Unitary transformation law for the `(2, 0)`-Bismut curvature `bismutCurv20`. -/
theorem bismutCurv20_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i j k l : Fin n) : (e.rotate U).bismutCurv20 i j k l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * U.1 j b * U.1 k c * star (U.1 l d) * e.bismutCurv20 a b c d := by
  have hΓ := isTensor12Rotate_bismutGamma e U; have hC := isTensor12Rotate_structC e U
  let w (a b c d : Fin n) : ℂ := U.1 i a * U.1 j b * U.1 k c * star (U.1 l d)
  simp only [bismutCurv20_def, connCurv20_def, Finset.sum_sub_distrib]
  have h1 := sum_orthog_relabel (sum_star_mul_unitary U) 2 1 3 0 (by decide) _ _
    (fun r ↦ f12_1 hΓ r k j) (fun r ↦ f12_2 hΓ l r i) w
    (fun a b c d r ↦ e.bismutGamma r c b * e.bismutGamma d r a) fun _ _ ↦ by dsimp only [w]; ring
  have h2 := sum_orthog_relabel (sum_star_mul_unitary U) 2 0 3 1 (by decide) _ _
    (fun r ↦ f12_1 hΓ r k i) (fun r ↦ f12_2 hΓ l r j) w
    (fun a b c d r ↦ e.bismutGamma r c a * e.bismutGamma d r b) fun _ _ ↦ by dsimp only [w]; ring
  have h3 := sum_orthog_relabel (sum_star_mul_unitary U) 0 1 3 2 (by decide) _ _
    (fun r ↦ f12_1 hC r i j) (fun r ↦ f12_3 hΓ l k r) w
    (fun a b c d r ↦ e.structC r a b * e.bismutGamma d c r) fun _ _ ↦ by dsimp only [w]; ring
  rw [h1, h2, h3]; simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [w, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem trace_third_fourth_rotate (U : Matrix.unitaryGroup (Fin n) ℂ)
    (w : Fin n → Fin n → ℂ) (R : Fin n → Fin n → Fin n → Fin n → ℂ) :
    ∑ r : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        w a b * U.1 r c * star (U.1 r d) * R a b c d =
      ∑ a : Fin n, ∑ b : Fin n, w a b * ∑ c : Fin n, R a b c c := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
  have hd (d : Fin n) :
      ∑ r : Fin n, w a b * U.1 r c * star (U.1 r d) * R a b c d =
        (if c = d then 1 else 0) * (w a b * R a b c d) := by
    rw [← sum_unitary_mul_star U c d, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hd]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Unitary transformation law for the `(1, 1)`-Bismut Ricci tensor `bismutRic11`. -/
theorem bismutRic11_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i j : Fin n) : (e.rotate U).bismutRic11 i j =
      ∑ a : Fin n, ∑ b : Fin n, U.1 i a * star (U.1 j b) * e.bismutRic11 a b := by
  simp only [bismutRic11_def, e.bismutCurv11_rotate U]
  exact trace_third_fourth_rotate U (fun a b ↦ U.1 i a * star (U.1 j b)) e.bismutCurv11

/-- Unitary transformation law for the `(2, 0)`-Bismut Ricci tensor `bismutRic20`. -/
theorem bismutRic20_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i j : Fin n) : (e.rotate U).bismutRic20 i j =
      ∑ a : Fin n, ∑ b : Fin n, U.1 i a * U.1 j b * e.bismutRic20 a b := by
  simp only [bismutRic20_def, e.bismutCurv20_rotate U]
  exact trace_third_fourth_rotate U (fun a b ↦ U.1 i a * U.1 j b) e.bismutCurv20

/-- Unitary transformation law for `torsionCovDerivHol` under the Bismut connection. -/
theorem torsionCovDerivHol_bismutGamma_rotate (e : J.UnitaryFrame n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (j i k l : Fin n) :
    (e.rotate U).torsionCovDerivHol (e.rotate U).bismutGamma j i k l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * U.1 l d *
          e.torsionCovDerivHol e.bismutGamma a b c d := by
  have hT := e.chernTorsion_rotate U; have hΓ := isTensor12Rotate_bismutGamma e U
  let w (a b c d : Fin n) : ℂ := star (U.1 j a) * U.1 i b * U.1 k c * U.1 l d
  simp only [torsionCovDerivHol_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, neg_mul,
    Finset.sum_neg_distrib]
  have h1 := sum_orthog_relabel (sum_unitary_mul_star U) 0 2 1 3 (by decide) _ _
    (fun r ↦ f12_2 hT j r k) (fun r ↦ f12_1 hΓ r i l) w
    (fun a b c d r ↦ e.chernTorsion a r c * e.bismutGamma r b d) fun _ _ ↦ by dsimp only [w]; ring
  have h2 := sum_orthog_relabel (sum_unitary_mul_star U) 0 1 2 3 (by decide) _ _
    (fun r ↦ f12_3 hT j i r) (fun r ↦ f12_1 hΓ r k l) w
    (fun a b c d r ↦ e.chernTorsion a b r * e.bismutGamma r c d) fun _ _ ↦ by dsimp only [w]; ring
  have h3 := sum_orthog_relabel (sum_star_mul_unitary U) 1 2 0 3 (by decide) _ _
    (fun r ↦ f12_1 hT r i k) (fun r ↦ f12_2 hΓ j r l) w
    (fun a b c d r ↦ e.chernTorsion r b c * e.bismutGamma a r d) fun _ _ ↦ by dsimp only [w]; ring
  rw [h1, h2, h3]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [w, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unitary transformation law for `torsionCovDerivAntihol` under the Bismut connection. -/
theorem torsionCovDerivAntihol_bismutGamma_rotate (e : J.UnitaryFrame n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (j i k l : Fin n) :
    (e.rotate U).torsionCovDerivAntihol (e.rotate U).bismutGamma j i k l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        star (U.1 j a) * U.1 i b * U.1 k c * star (U.1 l d) *
          e.torsionCovDerivAntihol e.bismutGamma a b c d := by
  have hT := e.chernTorsion_rotate U; have hΓ := isTensor12Rotate_bismutGamma e U
  let w (a b c d : Fin n) : ℂ := star (U.1 j a) * U.1 i b * U.1 k c * star (U.1 l d)
  simp only [torsionCovDerivAntihol_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := sum_orthog_relabel (sum_unitary_mul_star U) 0 2 1 3 (by decide) _ _
    (fun r ↦ f12_2 hT j r k) (fun r ↦ fs12_2 hΓ i r l) w
    (fun a b c d r ↦ e.chernTorsion a r c * star (e.bismutGamma b r d))
    fun _ _ ↦ by dsimp only [w]; ring
  have h2 := sum_orthog_relabel (sum_unitary_mul_star U) 0 1 2 3 (by decide) _ _
    (fun r ↦ f12_3 hT j i r) (fun r ↦ fs12_2 hΓ k r l) w
    (fun a b c d r ↦ e.chernTorsion a b r * star (e.bismutGamma c r d))
    fun _ _ ↦ by dsimp only [w]; ring
  have h3 := sum_orthog_relabel (sum_star_mul_unitary U) 1 2 0 3 (by decide) _ _
    (fun r ↦ f12_1 hT r i k) (fun r ↦ fs12_1 hΓ r j l) w
    (fun a b c d r ↦ e.chernTorsion r b c * star (e.bismutGamma r a d))
    fun _ _ ↦ by dsimp only [w]; ring
  rw [h1, h2, h3]; simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [w, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unitary transformation law for the pluriclosed tensor `sktTensor`. -/
theorem sktTensor_rotate (e : J.UnitaryFrame n) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i k j l : Fin n) : (e.rotate U).sktTensor i k j l =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) * e.sktTensor a c b d := by
  have hskt : (e.rotate U).sktTensor i k j l =
      (e.rotate U).bismutCurv11 i j k l - (e.rotate U).bismutCurv11 k j i l -
        (e.rotate U).torsionCovDerivAntihol (e.rotate U).bismutGamma l i k j := by
    linear_combination -(e.rotate U).bismutCurv11_sub_swap_eq i j k l
  rw [hskt, e.bismutCurv11_rotate U i j k l, e.bismutCurv11_rotate U k j i l,
    e.torsionCovDerivAntihol_bismutGamma_rotate U l i k j]
  have hswap : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      U.1 k a * star (U.1 j b) * U.1 i c * star (U.1 l d) * e.bismutCurv11 a b c d =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) * e.bismutCurv11 c b a d :=
    sum4_swap13 _ _ fun _ _ _ _ ↦ by ring
  have hcov : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      star (U.1 l a) * U.1 i b * U.1 k c * star (U.1 j d) *
        e.torsionCovDerivAntihol e.bismutGamma a b c d =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) *
          e.torsionCovDerivAntihol e.bismutGamma d a c b :=
    sum4_relabel 3 0 2 1 (by decide) _ _ fun _ ↦ by ring
  rw [hswap, hcov]; simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  linear_combination (U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d)) *
    e.bismutCurv11_sub_swap_eq a b c d

end UnitaryTransformations

end UnitaryFrame

/-! ### 5. Frame-Independent Geometric Predicates on `HermitianStructure` -/

section GeometricPredicates

private theorem forall_frame_iff_of_rotate_invariant (P : ∀ {m : ℕ}, J.UnitaryFrame m → Prop)
    (hrot : ∀ {m : ℕ} (e : J.UnitaryFrame m) (U : Matrix.unitaryGroup (Fin m) ℂ),
      P e → P (e.rotate U))
    {n : ℕ} (e : J.UnitaryFrame n) : (∀ {m : ℕ} (e' : J.UnitaryFrame m), P e') ↔ P e := by
  refine ⟨fun h ↦ h e, fun he m e' ↦ ?_⟩
  have hnm : n = m := e.finrank_holSubalgebra_eq.symm.trans e'.finrank_holSubalgebra_eq
  subst hnm; obtain ⟨U, rfl⟩ := e.exists_unitary_rotate_eq e'; exact hrot e U he

private theorem kahlerLike_rotate_invariant {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    {R R' : Fin m → Fin m → Fin m → Fin m → ℂ}
    (hrot : ∀ i j k l, R' i j k l = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      U.1 i a * star (U.1 j b) * U.1 k c * star (U.1 l d) * R a b c d)
    (hsym : ∀ a b c d, R a b c d = R c b a d) (i j k l : Fin m) :
    R' i j k l = R' k j i l := by
  rw [hrot i j k l, hrot k j i l]; symm
  exact UnitaryFrame.sum4_swap13 _ _ fun a b c d ↦ by rw [hsym c b a d]; ring

/-- A Hermitian structure `J` on `L` is *Kähler* if its Chern torsion vanishes in every unitary
frame. -/
def IsKahler (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (j i k : Fin n), e.chernTorsion j i k = 0

theorem isKahler_def (J : HermitianStructure L) :
    J.IsKahler ↔ ∀ {n : ℕ} (e : J.UnitaryFrame n) (j i k : Fin n), e.chernTorsion j i k = 0 :=
  Iff.rfl

/-- Frame-independence of `IsKahler`: it suffices to check `chernTorsion = 0` on a single frame. -/
theorem isKahler_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsKahler ↔ ∀ j i k, e.chernTorsion j i k = 0 :=
  forall_frame_iff_of_rotate_invariant (P := fun f ↦ ∀ j i k, f.chernTorsion j i k = 0)
    (fun f U hf ↦ (f.chernTorsion_eq_zero_iff_rotate U).mpr hf) e

/-- A Hermitian structure `J` on `L` is *balanced* (semi-Kähler) if its Gauduchon torsion
`(1, 0)`-form `η` vanishes in every unitary frame. -/
def IsBalanced (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (i : Fin n), e.gauduchonEta i = 0

theorem isBalanced_def (J : HermitianStructure L) :
    J.IsBalanced ↔ ∀ {n : ℕ} (e : J.UnitaryFrame n) (i : Fin n), e.gauduchonEta i = 0 := Iff.rfl

/-- Frame-independence of `IsBalanced`: it suffices to check `gauduchonEta = 0` on one frame. -/
theorem isBalanced_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsBalanced ↔ ∀ i, e.gauduchonEta i = 0 :=
  forall_frame_iff_of_rotate_invariant (P := fun f ↦ ∀ i, f.gauduchonEta i = 0)
    (fun f U hf i ↦ by rw [f.gauduchonEta_rotate U]; simp [hf]) e

/-- A Hermitian structure `J` on `L` is *pluriclosed* (SKT) if `sktTensor = 0` in every frame. -/
def IsPluriclosed (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (i k j l : Fin n), e.sktTensor i k j l = 0

theorem isPluriclosed_def (J : HermitianStructure L) :
    J.IsPluriclosed ↔
      ∀ {n : ℕ} (e : J.UnitaryFrame n) (i k j l : Fin n), e.sktTensor i k j l = 0 := Iff.rfl

/-- Frame-independence of `IsPluriclosed`: it suffices to check `sktTensor = 0` on one frame. -/
theorem isPluriclosed_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsPluriclosed ↔ ∀ i k j l, e.sktTensor i k j l = 0 :=
  forall_frame_iff_of_rotate_invariant (P := fun f ↦ ∀ i k j l, f.sktTensor i k j l = 0)
    (fun f U hf i k j l ↦ by rw [f.sktTensor_rotate U]; simp [hf]) e

/-- A Hermitian structure `J` on `L` is *Chern flat* if `chernCurv = 0` in every unitary frame. -/
def IsChernFlat (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j k l : Fin n), e.chernCurv i j k l = 0

theorem isChernFlat_def (J : HermitianStructure L) :
    J.IsChernFlat ↔
      ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j k l : Fin n), e.chernCurv i j k l = 0 := Iff.rfl

/-- Frame-independence of `IsChernFlat`: it suffices to check `chernCurv = 0` on one frame. -/
theorem isChernFlat_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsChernFlat ↔ ∀ i j k l, e.chernCurv i j k l = 0 :=
  forall_frame_iff_of_rotate_invariant (P := fun f ↦ ∀ i j k l, f.chernCurv i j k l = 0)
    (fun f U hf i j k l ↦ by rw [f.chernCurv_rotate U]; simp [hf]) e

/-- A Hermitian structure `J` on `L` is *Chern Kähler-like* if `R_{i j̄ k l̄} = R_{k j̄ i l̄}` in
every unitary frame. -/
def IsChernKahlerLike (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j k l : Fin n), e.chernCurv i j k l = e.chernCurv k j i l

theorem isChernKahlerLike_def (J : HermitianStructure L) :
    J.IsChernKahlerLike ↔ ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j k l : Fin n),
      e.chernCurv i j k l = e.chernCurv k j i l := Iff.rfl

/-- Frame-independence of `IsChernKahlerLike` across unitary frames. -/
theorem isChernKahlerLike_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsChernKahlerLike ↔ ∀ i j k l, e.chernCurv i j k l = e.chernCurv k j i l :=
  forall_frame_iff_of_rotate_invariant
    (P := fun f ↦ ∀ i j k l, f.chernCurv i j k l = f.chernCurv k j i l)
    (fun f U hf ↦ kahlerLike_rotate_invariant U (f.chernCurv_rotate U) hf) e

/-- A Hermitian structure `J` on `L` is *Bismut Ricci-flat* (CYT) if both `bismutRic11` and
`bismutRic20` vanish in every unitary frame. -/
def IsBismutRicciFlat (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j : Fin n), e.bismutRic11 i j = 0 ∧ e.bismutRic20 i j = 0

theorem isBismutRicciFlat_def (J : HermitianStructure L) :
    J.IsBismutRicciFlat ↔ ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j : Fin n),
      e.bismutRic11 i j = 0 ∧ e.bismutRic20 i j = 0 := Iff.rfl

/-- Frame-independence of `IsBismutRicciFlat` across unitary frames. -/
theorem isBismutRicciFlat_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsBismutRicciFlat ↔ ∀ i j, e.bismutRic11 i j = 0 ∧ e.bismutRic20 i j = 0 :=
  forall_frame_iff_of_rotate_invariant
    (P := fun f ↦ ∀ i j, f.bismutRic11 i j = 0 ∧ f.bismutRic20 i j = 0)
    (fun f U hf i j ↦ by
      rw [f.bismutRic11_rotate U, f.bismutRic20_rotate U]
      exact ⟨by simp [fun a b ↦ (hf a b).1], by simp [fun a b ↦ (hf a b).2]⟩) e

/-- A Hermitian structure `J` on `L` is *Bismut torsion-parallel* (BTP) if `∇^b T = 0` in every
unitary frame. -/
def IsBismutTorsionParallel (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (j i k l : Fin n),
    e.torsionCovDerivHol e.bismutGamma j i k l = 0 ∧
      e.torsionCovDerivAntihol e.bismutGamma j i k l = 0

theorem isBismutTorsionParallel_def (J : HermitianStructure L) :
    J.IsBismutTorsionParallel ↔ ∀ {n : ℕ} (e : J.UnitaryFrame n) (j i k l : Fin n),
      e.torsionCovDerivHol e.bismutGamma j i k l = 0 ∧
        e.torsionCovDerivAntihol e.bismutGamma j i k l = 0 := Iff.rfl

/-- Frame-independence of `IsBismutTorsionParallel` across unitary frames. -/
theorem isBismutTorsionParallel_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsBismutTorsionParallel ↔ ∀ j i k l, e.torsionCovDerivHol e.bismutGamma j i k l = 0 ∧
      e.torsionCovDerivAntihol e.bismutGamma j i k l = 0 :=
  forall_frame_iff_of_rotate_invariant
    (P := fun f ↦ ∀ j i k l, f.torsionCovDerivHol f.bismutGamma j i k l = 0 ∧
      f.torsionCovDerivAntihol f.bismutGamma j i k l = 0)
    (fun f U hf j i k l ↦ by
      rw [f.torsionCovDerivHol_bismutGamma_rotate U, f.torsionCovDerivAntihol_bismutGamma_rotate U]
      exact ⟨by simp [fun a b c d ↦ (hf a b c d).1], by simp [fun a b c d ↦ (hf a b c d).2]⟩) e

/-- A Hermitian structure `J` on `L` is *Bismut Kähler-like* (BKL) if `R^b_{ijk l̄} = 0` and
`R^b_{i j̄ k l̄} = R^b_{k j̄ i l̄}` in every unitary frame. -/
def IsBismutKahlerLike (J : HermitianStructure L) : Prop :=
  ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j k l : Fin n),
    e.bismutCurv20 i j k l = 0 ∧ e.bismutCurv11 i j k l = e.bismutCurv11 k j i l

theorem isBismutKahlerLike_def (J : HermitianStructure L) :
    J.IsBismutKahlerLike ↔ ∀ {n : ℕ} (e : J.UnitaryFrame n) (i j k l : Fin n),
      e.bismutCurv20 i j k l = 0 ∧ e.bismutCurv11 i j k l = e.bismutCurv11 k j i l := Iff.rfl

/-- Frame-independence of `IsBismutKahlerLike` across unitary frames. -/
theorem isBismutKahlerLike_iff_of_frame (e : J.UnitaryFrame n) :
    J.IsBismutKahlerLike ↔
      ∀ i j k l, e.bismutCurv20 i j k l = 0 ∧ e.bismutCurv11 i j k l = e.bismutCurv11 k j i l :=
  forall_frame_iff_of_rotate_invariant
    (P := fun f ↦ ∀ i j k l,
      f.bismutCurv20 i j k l = 0 ∧ f.bismutCurv11 i j k l = f.bismutCurv11 k j i l)
    (fun f U hf i j k l ↦
      ⟨by rw [f.bismutCurv20_rotate U]; simp [fun a b c d ↦ (hf a b c d).1],
        kahlerLike_rotate_invariant U (f.bismutCurv11_rotate U)
          (fun a b c d ↦ (hf a b c d).2) i j k l⟩) e

/-- Every Kähler Hermitian structure is balanced. -/
theorem isBalanced_of_isKahler (h : J.IsKahler) : J.IsBalanced :=
  fun e i ↦ by rw [UnitaryFrame.gauduchonEta_def]; exact Finset.sum_eq_zero fun r _ ↦ h e r r i

/-- Every Kähler Hermitian structure is pluriclosed. -/
theorem isPluriclosed_of_isKahler (h : J.IsKahler) : J.IsPluriclosed :=
  fun e _ _ _ _ ↦ by
    rw [UnitaryFrame.sktTensor_def]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [h e]

/-- Every Chern flat Hermitian structure is Chern Kähler-like. -/
theorem isChernKahlerLike_of_isChernFlat (h : J.IsChernFlat) : J.IsChernKahlerLike :=
  fun e i j k l ↦ by rw [h e i j k l, h e k j i l]

/-- Every Bismut torsion-parallel pluriclosed Hermitian structure is Bismut Kähler-like. -/
theorem isBismutKahlerLike_of_isBismutTorsionParallel_of_isPluriclosed
    (hBTP : J.IsBismutTorsionParallel) (hSKT : J.IsPluriclosed) : J.IsBismutKahlerLike := by
  intro _ e i j k l
  have h := e.isBKL_of_isBTP_and_isSKT (fun a b c d ↦ (hBTP e a b c d).1)
    (fun a b c d ↦ (hBTP e a b c d).2) (hSKT e)
  exact ⟨h.1 i j k l, h.2 i j k l⟩

end GeometricPredicates

end HermitianStructure

end LieAlgebra
