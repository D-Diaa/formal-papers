module

public import PaperLib.Combinatorics.FlaggedWeyl.Module
public import PaperLib.Combinatorics.KeyPolynomial.Demazure
public import PaperLib.Combinatorics.MatroidHodge.LorentzianProduct

/-!
# Un-Truncated Skyline Bounding Polynomials, Row Swaps, and Padding Stability

Standard Lean axioms combinatorics and polynomial infrastructure connecting un-truncated composition
skyline
columns on `Fin n` to the square padded grid `FlaggedWeyl.fullSkylineGrid`, together with adjacent
row-swap operations on `FlaggedWeyl.GridDiagram` and zero-padding stability for
`KeyPolynomial.keyPolynomial`.

## Main declarations

- **Un-truncated skyline columns & variable projection** (`FlaggedWeyl`):
  `FlaggedWeyl.skylineColumn`, `FlaggedWeyl.sum_card_skylineColumn`,
  `FlaggedWeyl.val_lt_of_mem_of_galeLe_fullSkylineGrid`, `FlaggedWeyl.projSkylinePoly`,
  `FlaggedWeyl.projSkylinePoly_rename_castLE`,
  `FlaggedWeyl.rename_castLE_projSkylinePoly_of_support`,
  `MvPolynomial.coeffLe_rename_iff_of_injective`.
- **Un-truncated skyline bounding polynomials on `Fin n`** (`FlaggedWeyl`):
  `FlaggedWeyl.skylineMinPoly`, `FlaggedWeyl.skylineMaxPoly`,
  `FlaggedWeyl.rename_castLE_skylineMinPoly`, `FlaggedWeyl.rename_castLE_skylineMaxPoly`,
  `FlaggedWeyl.skylineMinPoly_coeffLe_skylineMaxPoly`,
  `FlaggedWeyl.skylineMaxPoly_eq_prod_columnSum`,
  `FlaggedWeyl.map_skylineMaxPoly_eq_prod_basisGenPoly`,
  `FlaggedWeyl.skylineMaxPoly_eq_prod_basisGenPoly`,
  `FlaggedWeyl.skylineMaxPoly_eq_maxPoly_skylineGrid_of_le`,
  `FlaggedWeyl.skylineMinPoly_eq_minPoly_skylineGrid_of_le`,
  `FlaggedWeyl.skylineMaxPoly_isHomogeneous`, `FlaggedWeyl.isLorentzian_map_skylineMaxPoly`.
- **Adjacent row swaps & key-polynomial padding stability** (`FlaggedWeyl`):
  `FlaggedWeyl.swapRows`, `FlaggedWeyl.swapRows_swapRows`, `FlaggedWeyl.swapRows_skylineGrid`,
  `FlaggedWeyl.keyPolynomial_padComposition_eq_rename`.
- **Northwest & percentage-avoiding diagrams and Magyar orthodontia** (`FlaggedWeyl`):
  `FlaggedWeyl.GridDiagram.IsNorthwest`, `FlaggedWeyl.GridDiagram.IsPercentageAvoiding`,
  `FlaggedWeyl.GridDiagram.IsNorthwest.isPercentageAvoiding`,
  `FlaggedWeyl.isNorthwest_rotheDiagram`, `FlaggedWeyl.isPercentageAvoiding_rotheDiagram`,
  `FlaggedWeyl.isNorthwest_skylineGrid`, `FlaggedWeyl.isPercentageAvoiding_skylineGrid`,
  `FlaggedWeyl.isNorthwest_fullSkylineGrid`, `FlaggedWeyl.isPercentageAvoiding_fullSkylineGrid`,
  `FlaggedWeyl.GridDiagram.IsPercentageAvoiding.swapRows_of_strandSucc_imp_strand`,
  `FlaggedWeyl.GridDiagram.IsPercentageAvoiding.swapRows_of_strand_imp_strandSucc`,
  `FlaggedWeyl.GridDiagram.IsNorthwest.swapRows_of_strand_imp_strandSucc`,
  `FlaggedWeyl.GridDiagram.IsPercentageAvoiding.exists_orthodontia_step`,
  `FlaggedWeyl.isPercentageAvoiding_and_not_isNorthwest_witness`,
  `FlaggedWeyl.not_isPercentageAvoiding_finTwo_witness`.
-/

@[expose] public section

namespace MvPolynomial

/-- Renaming variables along an injective map reflects and preserves `MvPolynomial.CoeffLe`. -/
theorem coeffLe_rename_iff_of_injective {σ τ R : Type*} [CommSemiring R] [PartialOrder R]
    {ι : σ → τ} (hι : Function.Injective ι) {f g : MvPolynomial σ R} :
    (rename ι f).CoeffLe (rename ι g) ↔ f.CoeffLe g := by
  classical
  refine ⟨fun h m ↦ ?_, fun h m' ↦ ?_⟩
  · have hm := h (m.mapDomain ι)
    rwa [coeff_rename_mapDomain ι hι, coeff_rename_mapDomain ι hι] at hm
  · by_cases hex : ∃ m : σ →₀ ℕ, m.mapDomain ι = m'
    · obtain ⟨m, rfl⟩ := hex
      rw [coeff_rename_mapDomain ι hι, coeff_rename_mapDomain ι hι]
      exact h m
    · push Not at hex
      rw [coeff_rename_eq_zero _ _ _ fun u hu ↦ False.elim (hex u hu),
        coeff_rename_eq_zero _ _ _ fun u hu ↦ False.elim (hex u hu)]

end MvPolynomial

namespace FlaggedWeyl

open MvPolynomial TauCeti.BraidGroup

/-! ### Section 1: Un-Truncated Skyline Columns and Padded Support Bounds -/

section SkylineColumnsAndProjection

/-- Column `j : ℕ` of the un-truncated skyline diagram of a weak composition `α : Fin n → ℕ`,
consisting of all row indices `i : Fin n` with `j < α i`. -/
def skylineColumn {n : ℕ} (α : Fin n → ℕ) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ j < α i

theorem skylineColumn_def {n : ℕ} (α : Fin n → ℕ) (j : ℕ) :
    skylineColumn α j = Finset.univ.filter fun i : Fin n ↦ j < α i := rfl

@[simp, grind =]
theorem mem_skylineColumn_iff {n : ℕ} {α : Fin n → ℕ} {j : ℕ} {i : Fin n} :
    i ∈ skylineColumn α j ↔ j < α i := by
  simp [skylineColumn_def]

/-- For `j : Fin n`, `skylineColumn α j.val` agrees with column `j` of `skylineGrid α`. -/
theorem skylineColumn_eq_skylineGrid {n : ℕ} (α : Fin n → ℕ) (j : Fin n) :
    skylineColumn α j.val = skylineGrid α j := by
  ext i; simp

/-- Every column at or beyond `Finset.univ.sup α` is empty. -/
theorem skylineColumn_eq_empty_of_ge {n : ℕ} {α : Fin n → ℕ} {j : ℕ}
    (hj : Finset.univ.sup α ≤ j) : skylineColumn α j = ∅ := by
  ext i
  simp only [mem_skylineColumn_iff, Finset.notMem_empty, iff_false, not_lt]
  exact (Finset.le_sup (f := α) (Finset.mem_univ i)).trans hj

/-- Total box count across all active columns of `skylineColumn α` equals `∑ i : Fin n, α i`. -/
theorem sum_card_skylineColumn {n : ℕ} (α : Fin n → ℕ) :
    ∑ j ∈ Finset.range (Finset.univ.sup α), (skylineColumn α j).card = ∑ i : Fin n, α i := by
  simp_rw [skylineColumn_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hflt : (Finset.range (Finset.univ.sup α)).filter (· < α i) = Finset.range (α i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hj ↦ lt_of_lt_of_le hj (Finset.le_sup (f := α) (Finset.mem_univ i))
  rw [← Finset.sum_filter, hflt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Every element in any Gale subset `S ≤ fullSkylineGrid α j` has row index strictly below `n`. -/
theorem val_lt_of_mem_of_galeLe_fullSkylineGrid {n : ℕ} {α : Fin n → ℕ}
    {j : Fin (skylineGridSize α)} {S : Finset (Fin (skylineGridSize α))}
    (hS : S.GaleLe (fullSkylineGrid α j)) {i : Fin (skylineGridSize α)} (hi : i ∈ S) :
    i.val < n := by
  by_cases hne : (fullSkylineGrid α j).Nonempty
  · let m := (fullSkylineGrid α j).max' hne
    have hm_mem : m ∈ fullSkylineGrid α j := Finset.max'_mem _ hne
    obtain ⟨hm_lt, -⟩ := mem_fullSkylineGrid_iff.mp hm_mem
    obtain ⟨hcard, hle_flt⟩ := (Finset.galeLe_iff_card_filter_le S (fullSkylineGrid α j)).mp hS
    have hD_flt : (fullSkylineGrid α j).filter (· ≤ m) = fullSkylineGrid α j :=
      Finset.filter_eq_self.mpr fun x hx ↦ Finset.le_max' _ x hx
    have hS_card : S.card ≤ (S.filter (· ≤ m)).card := by
      rw [hcard, ← hD_flt]; exact hle_flt m
    have hS_eq : S.filter (· ≤ m) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hS_card
    have hi_flt : i ∈ S.filter (· ≤ m) := by rwa [hS_eq]
    have him : i ≤ m := (Finset.mem_filter.mp hi_flt).2
    exact lt_of_le_of_lt (Fin.le_def.mp him) hm_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.galeLe_empty_iff] at hS
    subst hS
    exact absurd hi (Finset.notMem_empty i)

/-- Every Gale subdiagram `C ≤ fullSkylineGrid α` has zero row weight in all padded rows `i ≥ n`. -/
theorem diagramRowWeight_apply_eq_zero_of_le_fullSkylineGrid {n : ℕ} {α : Fin n → ℕ}
    {C : GridDiagram (skylineGridSize α)} (hC : C.Le (fullSkylineGrid α))
    {i : Fin (skylineGridSize α)} (hi : n ≤ i.val) :
    diagramRowWeight C i = 0 := by
  rw [diagramRowWeight_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hij
  exact absurd (val_lt_of_mem_of_galeLe_fullSkylineGrid (hC j) hij) (not_lt_of_ge hi)

/-- Every exponent vector in the support of `minPoly (fullSkylineGrid α)` vanishes on `i ≥ n`. -/
theorem apply_eq_zero_of_mem_support_minPoly_fullSkylineGrid {n : ℕ} {α : Fin n → ℕ}
    {m : Fin (skylineGridSize α) →₀ ℕ} (hm : m ∈ (minPoly (fullSkylineGrid α)).support)
    {i : Fin (skylineGridSize α)} (hi : n ≤ i.val) : m i = 0 := by
  rw [mem_support_iff, coeff_minPoly] at hm
  by_cases hex : ∃ C : GridDiagram (skylineGridSize α),
      C.Le (fullSkylineGrid α) ∧ diagramRowWeight C = m
  · obtain ⟨C, hC, rfl⟩ := hex
    exact diagramRowWeight_apply_eq_zero_of_le_fullSkylineGrid hC hi
  · exact absurd (ite_eq_right hex) hm

/-- Every exponent vector in the support of `maxPoly (fullSkylineGrid α)` vanishes on `i ≥ n`. -/
theorem apply_eq_zero_of_mem_support_maxPoly_fullSkylineGrid {n : ℕ} {α : Fin n → ℕ}
    {m : Fin (skylineGridSize α) →₀ ℕ} (hm : m ∈ (maxPoly (fullSkylineGrid α)).support)
    {i : Fin (skylineGridSize α)} (hi : n ≤ i.val) : m i = 0 := by
  rw [mem_support_iff, coeff_maxPoly, Nat.cast_ne_zero] at hm
  obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm)
  rw [Finset.mem_filter, mem_galeSubdiagrams_iff] at hC
  exact hC.2 ▸ diagramRowWeight_apply_eq_zero_of_le_fullSkylineGrid hC.1 hi

/-- Every exponent vector in the support of `flaggedWeylDualChar K (fullSkylineGrid α)` vanishes on
`i ≥ n`. -/
theorem apply_eq_zero_of_mem_support_flaggedWeylDualChar_fullSkylineGrid (K : Type*) [Field K]
    {n : ℕ} {α : Fin n → ℕ} {m : Fin (skylineGridSize α) →₀ ℕ}
    (hm : m ∈ (flaggedWeylDualChar K (fullSkylineGrid α)).support)
    {i : Fin (skylineGridSize α)} (hi : n ≤ i.val) : m i = 0 := by
  obtain ⟨C, hC, rfl⟩ := (mem_support_flaggedWeylDualChar_iff K (fullSkylineGrid α) m).mp hm
  exact diagramRowWeight_apply_eq_zero_of_le_fullSkylineGrid hC hi

/-- Variable-projection algebra homomorphism from `MvPolynomial (Fin (skylineGridSize α)) R` to
`MvPolynomial (Fin n) R` sending `X i` to `X ⟨i.val, hi⟩` for `i.val < n` and to `0` for `i ≥ n`. -/
noncomputable def projSkylinePoly (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    MvPolynomial (Fin (skylineGridSize α)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun i ↦ if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 0

theorem projSkylinePoly_def (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    projSkylinePoly R α =
      MvPolynomial.aeval fun i ↦ if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else 0 := rfl

@[simp, grind =]
theorem projSkylinePoly_X_of_lt (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ)
    {i : Fin (skylineGridSize α)} (hi : i.val < n) :
    projSkylinePoly R α (X i) = X ⟨i.val, hi⟩ := by
  simp [projSkylinePoly_def, hi]

@[simp, grind =]
theorem projSkylinePoly_X_of_ge (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ)
    {i : Fin (skylineGridSize α)} (hi : n ≤ i.val) :
    projSkylinePoly R α (X i) = 0 := by
  simp [projSkylinePoly_def, not_lt_of_ge hi]

theorem projSkylinePoly_C (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) (c : R) :
    projSkylinePoly R α (C c) = C c := by
  simp [projSkylinePoly_def]

/-- `projSkylinePoly R α` is a left inverse to `rename (Fin.castLE (le_skylineGridSize_left α))`. -/
@[simp]
theorem projSkylinePoly_rename_castLE (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ)
    (f : MvPolynomial (Fin n) R) :
    projSkylinePoly R α (rename (Fin.castLE (le_skylineGridSize_left α)) f) = f := by
  have hcomp : (projSkylinePoly R α).comp (rename (Fin.castLE (le_skylineGridSize_left α))) =
      AlgHom.id R (MvPolynomial (Fin n) R) := by
    ext i
    simp [projSkylinePoly_def, i.isLt]
  exact DFunLike.congr_fun hcomp f

/-- `rename (Fin.castLE (le_skylineGridSize_left α))` is injective on `MvPolynomial (Fin n) R`. -/
theorem rename_castLE_skyline_injective (R : Type*) [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    Function.Injective
      (rename (Fin.castLE (le_skylineGridSize_left α)) :
        MvPolynomial (Fin n) R → MvPolynomial (Fin (skylineGridSize α)) R) :=
  Function.LeftInverse.injective (projSkylinePoly_rename_castLE R α)

/-- `projSkylinePoly` commutes with scalar ring homomorphisms `φ : R →+* S`. -/
theorem map_projSkylinePoly {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {n : ℕ} (α : Fin n → ℕ) (g : MvPolynomial (Fin (skylineGridSize α)) R) :
    MvPolynomial.map φ (projSkylinePoly R α g) = projSkylinePoly S α (MvPolynomial.map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, hp]
    by_cases hi : i.val < n
    · simp [hi]
    · simp [not_lt.mp hi]

/-- On any polynomial `g` whose support vanishes on `i ≥ n`, `rename (Fin.castLE ...)` recovers `g`
from `projSkylinePoly R α g`. -/
theorem rename_castLE_projSkylinePoly_of_support {R : Type*} [CommSemiring R] {n : ℕ}
    (α : Fin n → ℕ) {g : MvPolynomial (Fin (skylineGridSize α)) R}
    (hg : ∀ m ∈ g.support, ∀ i : Fin (skylineGridSize α), n ≤ i.val → m i = 0) :
    rename (Fin.castLE (le_skylineGridSize_left α)) (projSkylinePoly R α g) = g := by
  classical
  conv_rhs => rw [g.as_sum]
  have hsum : projSkylinePoly R α g =
      ∑ m ∈ g.support, projSkylinePoly R α (monomial m (g.coeff m)) := by
    conv_lhs => rw [g.as_sum]
    exact map_sum _ _ _
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  let emb : Fin n ↪ Fin (skylineGridSize α) :=
    ⟨Fin.castLE (le_skylineGridSize_left α), Fin.castLE_injective (le_skylineGridSize_left α)⟩
  let m₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ m (emb i)
  have hm_eq : m₀.mapDomain (Fin.castLE (le_skylineGridSize_left α)) = m := by
    ext j
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp_rw [Finsupp.single_apply]
    by_cases hj : j.val < n
    · rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin n)]
      · have hj_eq : Fin.castLE (le_skylineGridSize_left α) ⟨j.val, hj⟩ = j := Fin.ext rfl
        simp [m₀, emb, hj_eq]
      · intro k _ hk
        have hne : Fin.castLE (le_skylineGridSize_left α) k ≠ j := fun h ↦
          hk (Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hg m hm j (not_lt.mp hj)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : Fin.castLE (le_skylineGridSize_left α) k ≠ j := fun h ↦
        hj (by simpa [Fin.val_castLE] using h ▸ k.isLt)
      simp [hne]
  rw [← hm_eq, ← rename_monomial, projSkylinePoly_rename_castLE]

end SkylineColumnsAndProjection

/-! ### Section 2: Un-Truncated Skyline Bounding Polynomials on `Fin n` -/

section SkylineBoundsFin

/-- Un-truncated multiplicity-free lower bounding polynomial $\mathrm{Min}_\alpha(x) \in
\mathbb{Z}[x_0, \dots, x_{n-1}]$ of an arbitrary weak composition `α : Fin n → ℕ`. -/
noncomputable def skylineMinPoly {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  projSkylinePoly ℤ α (minPoly (fullSkylineGrid α))

theorem skylineMinPoly_def {n : ℕ} (α : Fin n → ℕ) :
    skylineMinPoly α = projSkylinePoly ℤ α (minPoly (fullSkylineGrid α)) := rfl

/-- Un-truncated upper bounding polynomial $\mathrm{Max}_\alpha(x) \in
\mathbb{Z}[x_0, \dots, x_{n-1}]$ of an arbitrary weak composition `α : Fin n → ℕ`. -/
noncomputable def skylineMaxPoly {n : ℕ} (α : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  projSkylinePoly ℤ α (maxPoly (fullSkylineGrid α))

theorem skylineMaxPoly_def {n : ℕ} (α : Fin n → ℕ) :
    skylineMaxPoly α = projSkylinePoly ℤ α (maxPoly (fullSkylineGrid α)) := rfl

/-- Embedding `skylineMinPoly α` into `Fin (skylineGridSize α)` recovers
`minPoly (fullSkylineGrid α)`. -/
@[simp]
theorem rename_castLE_skylineMinPoly {n : ℕ} (α : Fin n → ℕ) :
    rename (Fin.castLE (le_skylineGridSize_left α)) (skylineMinPoly α) =
      minPoly (fullSkylineGrid α) :=
  rename_castLE_projSkylinePoly_of_support α fun _ hm _ hi ↦
    apply_eq_zero_of_mem_support_minPoly_fullSkylineGrid hm hi

/-- Embedding `skylineMaxPoly α` into `Fin (skylineGridSize α)` recovers
`maxPoly (fullSkylineGrid α)`. -/
@[simp]
theorem rename_castLE_skylineMaxPoly {n : ℕ} (α : Fin n → ℕ) :
    rename (Fin.castLE (le_skylineGridSize_left α)) (skylineMaxPoly α) =
      maxPoly (fullSkylineGrid α) :=
  rename_castLE_projSkylinePoly_of_support α fun _ hm _ hi ↦
    apply_eq_zero_of_mem_support_maxPoly_fullSkylineGrid hm hi

/-- Coefficientwise inequality $\mathrm{Min}_\alpha(x) \le_{\mathrm{coeff}} \mathrm{Max}_\alpha(x)$
directly in `MvPolynomial (Fin n) ℤ`. -/
theorem skylineMinPoly_coeffLe_skylineMaxPoly {n : ℕ} (α : Fin n → ℕ) :
    (skylineMinPoly α).CoeffLe (skylineMaxPoly α) := by
  rw [← coeffLe_rename_iff_of_injective (Fin.castLE_injective (le_skylineGridSize_left α)),
    rename_castLE_skylineMinPoly, rename_castLE_skylineMaxPoly]
  exact minPoly_coeffLe_maxPoly (fullSkylineGrid α)

/-- Every monomial in the support of `skylineMinPoly α` has coefficient `1`. -/
theorem coeff_skylineMinPoly_eq_one_of_mem_support {n : ℕ} (α : Fin n → ℕ) {m : Fin n →₀ ℕ}
    (hm : m ∈ (skylineMinPoly α).support) : (skylineMinPoly α).coeff m = 1 := by
  have hcast := Fin.castLE_injective (le_skylineGridSize_left α)
  have hcoeff : (skylineMinPoly α).coeff m =
      (minPoly (fullSkylineGrid α)).coeff
        (m.mapDomain (Fin.castLE (le_skylineGridSize_left α))) := by
    rw [← rename_castLE_skylineMinPoly α, coeff_rename_mapDomain _ hcast]
  rw [mem_support_iff, hcoeff] at hm
  rw [hcoeff]
  exact coeff_minPoly_eq_one_of_mem_support (fullSkylineGrid α) (mem_support_iff.mpr hm)

private lemma map_castLE_skylineColumn_eq_fullSkylineGrid {n : ℕ} (α : Fin n → ℕ)
    (j : Fin (skylineGridSize α)) :
    (skylineColumn α j.val).map
        ⟨Fin.castLE (le_skylineGridSize_left α),
          Fin.castLE_injective (le_skylineGridSize_left α)⟩ =
      fullSkylineGrid α j := by
  ext i
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_skylineColumn_iff,
    mem_fullSkylineGrid_iff]
  refine ⟨fun ⟨k, hk, hki⟩ ↦ ⟨hki ▸ k.isLt, by simpa [← hki] using hk⟩,
    fun ⟨hi, hj⟩ ↦ ⟨⟨i.val, hi⟩, hj, Fin.ext rfl⟩⟩

private lemma galeLe_map_castLE_iff {n N : ℕ} (h : n ≤ N) (C D : Finset (Fin n)) :
    (C.map ⟨Fin.castLE h, Fin.castLE_injective h⟩).GaleLe
      (D.map ⟨Fin.castLE h, Fin.castLE_injective h⟩) ↔ C.GaleLe D := by
  let emb : Function.Embedding (Fin n) (Fin N) := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hle_iff : ∀ a b : Fin n, emb a ≤ emb b ↔ a ≤ b := fun _ _ ↦ Iff.rfl
  have hmap_flt : ∀ (S : Finset (Fin n)) (x : Fin n),
      ((S.map emb).filter (· ≤ emb x)).card = (S.filter (· ≤ x)).card := fun S x ↦ by
    rw [← Finset.card_map emb]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_map]
    refine ⟨fun ⟨⟨a, ha, haz⟩, hzx⟩ ↦ ⟨a, ⟨ha, by subst haz; exact (hle_iff a x).mp hzx⟩, haz⟩,
      fun ⟨a, ⟨ha, hax⟩, haz⟩ ↦ ⟨⟨a, ha, haz⟩, by subst haz; exact (hle_iff a x).mpr hax⟩⟩
  change (C.map emb).GaleLe (D.map emb) ↔ C.GaleLe D
  rw [Finset.galeLe_iff_card_filter_le_mem, Finset.galeLe_iff_card_filter_le_mem,
    Finset.card_map, Finset.card_map]
  refine and_congr_right fun _ ↦ ⟨fun hflt x hx ↦ ?_, fun hflt y hy ↦ ?_⟩
  · have hy := hflt (emb x) (Finset.mem_map_of_mem emb hx)
    rwa [hmap_flt D x, hmap_flt C x] at hy
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [hmap_flt D x, hmap_flt C x]
    exact hflt x hx

private lemma projSkylinePoly_columnSum_fullSkylineGrid {n : ℕ} (α : Fin n → ℕ)
    (j : Fin (skylineGridSize α)) :
    projSkylinePoly ℤ α
        (∑ S ∈ Finset.univ.filter
            (fun S : Finset (Fin (skylineGridSize α)) ↦ S.GaleLe (fullSkylineGrid α j)),
          ∏ i ∈ S, (X i : MvPolynomial (Fin (skylineGridSize α)) ℤ)) =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j.val)),
        ∏ i ∈ C, (X i : MvPolynomial (Fin n) ℤ) := by
  let emb : Fin n ↪ Fin (skylineGridSize α) :=
    ⟨Fin.castLE (le_skylineGridSize_left α), Fin.castLE_injective (le_skylineGridSize_left α)⟩
  rw [map_sum]
  symm
  refine Finset.sum_bij (fun C _ ↦ C.map emb) ?_ ?_ ?_ ?_
  · intro C hC
    rw [Finset.mem_filter] at hC ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← map_castLE_skylineColumn_eq_fullSkylineGrid α j]
    exact (galeLe_map_castLE_iff (le_skylineGridSize_left α) C (skylineColumn α j.val)).mpr hC.2
  · intro C₁ _ C₂ _ heq
    ext x
    have := Finset.ext_iff.mp heq (emb x)
    simpa [emb] using this
  · intro S hS
    rw [Finset.mem_filter] at hS
    let C : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ emb k ∈ S
    have hCS : C.map emb = S := by
      ext y
      simp only [C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨k, hk, hky⟩ ↦ hky ▸ hk, fun hy ↦ ?_⟩
      have hlt := val_lt_of_mem_of_galeLe_fullSkylineGrid hS.2 hy
      exact ⟨⟨y.val, hlt⟩, by simpa [emb] using hy, Fin.ext rfl⟩
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hCS⟩
    rw [← galeLe_map_castLE_iff (le_skylineGridSize_left α), hCS,
      map_castLE_skylineColumn_eq_fullSkylineGrid]
    exact hS.2
  · intro C _
    rw [map_prod, Finset.prod_map]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [emb, k.isLt]

/-- Explicit columnwise Gale-subset product formula for `skylineMaxPoly α` directly in
`MvPolynomial (Fin n) ℤ`. -/
theorem skylineMaxPoly_eq_prod_columnSum {n : ℕ} (α : Fin n → ℕ) :
    skylineMaxPoly α =
      ∏ j ∈ Finset.range (Finset.univ.sup α),
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j)),
          ∏ i ∈ C, (X i : MvPolynomial (Fin n) ℤ) := by
  rw [skylineMaxPoly_def, maxPoly_eq_prod_columnSum, map_prod]
  simp_rw [projSkylinePoly_columnSum_fullSkylineGrid]
  have hsup : Finset.univ.sup α ≤ skylineGridSize α := le_max_right _ _
  have hsplit : (∏ j : Fin (skylineGridSize α),
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j.val)),
        ∏ i ∈ C, (X i : MvPolynomial (Fin n) ℤ)) =
      ∏ j ∈ Finset.range (skylineGridSize α),
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j)),
          ∏ i ∈ C, (X i : MvPolynomial (Fin n) ℤ) :=
    Fin.prod_univ_eq_prod_range
      (fun j ↦ ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j)),
        ∏ i ∈ C, (X i : MvPolynomial (Fin n) ℤ))
      (skylineGridSize α)
  rw [hsplit]
  symm
  refine Finset.prod_subset (Finset.range_mono hsup) fun j _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  have hempty : (Finset.univ.filter fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j)) =
      {∅} := by
    rw [skylineColumn_eq_empty_of_ge hnot]
    ext C; simp [Finset.galeLe_empty_iff]
  rw [hempty, Finset.sum_singleton, Finset.prod_empty]

/-- Over any commutative ring `R`, `skylineMaxPoly α` factors as the product of the
basis-generating polynomials of the lower Schubert matroids of its active columns
`skylineColumn α j` (`j < Finset.univ.sup α`). -/
theorem map_skylineMaxPoly_eq_prod_basisGenPoly (R : Type*) [CommRing R] {n : ℕ}
    (α : Fin n → ℕ) :
    MvPolynomial.map (Int.castRingHom R) (skylineMaxPoly α) =
      ∏ j : Fin (Finset.univ.sup α),
        (Matroid.lowerSchubertMatroid (skylineColumn α j.val)).basisGenPoly R := by
  rw [skylineMaxPoly_eq_prod_columnSum, map_prod, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Matroid.basisGenPoly_lowerSchubertMatroid, map_sum]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ MvPolynomial.map_X (Int.castRingHom R) i

/-- Integer lower-Schubert matroid factorization of `skylineMaxPoly α`. -/
theorem skylineMaxPoly_eq_prod_basisGenPoly {n : ℕ} (α : Fin n → ℕ) :
    skylineMaxPoly α =
      ∏ j : Fin (Finset.univ.sup α),
        (Matroid.lowerSchubertMatroid (skylineColumn α j.val)).basisGenPoly ℤ := by
  have h := map_skylineMaxPoly_eq_prod_basisGenPoly ℤ α
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext fun x ↦ by simp
  rwa [hid, MvPolynomial.map_id] at h

/-- When every part satisfies `α i ≤ n`, `skylineMaxPoly α` coincides with
`maxPoly (skylineGrid α)`. -/
theorem skylineMaxPoly_eq_maxPoly_skylineGrid_of_le {n : ℕ} {α : Fin n → ℕ}
    (hle : ∀ i : Fin n, α i ≤ n) :
    skylineMaxPoly α = maxPoly (skylineGrid α) := by
  have hsup : Finset.univ.sup α ≤ n := Finset.sup_le fun i _ ↦ hle i
  rw [skylineMaxPoly_eq_prod_columnSum, maxPoly_eq_prod_columnSum]
  have hsplit := Fin.prod_univ_eq_prod_range
    (fun j ↦ ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j)),
      ∏ i ∈ C, (X i : MvPolynomial (Fin n) ℤ)) n
  simp_rw [← skylineColumn_eq_skylineGrid]
  rw [hsplit]
  refine Finset.prod_subset (Finset.range_mono hsup) fun j _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  have hempty : (Finset.univ.filter fun C : Finset (Fin n) ↦ C.GaleLe (skylineColumn α j)) =
      {∅} := by
    rw [skylineColumn_eq_empty_of_ge hnot]
    ext C; simp [Finset.galeLe_empty_iff]
  rw [hempty, Finset.sum_singleton, Finset.prod_empty]

private lemma mem_support_minPoly_iff_mem_support_maxPoly {N : ℕ} (D : GridDiagram N)
    (m : Fin N →₀ ℕ) :
    m ∈ (minPoly D).support ↔ m ∈ (maxPoly D).support := by
  rw [mem_support_iff, mem_support_iff, coeff_minPoly, coeff_maxPoly, Nat.cast_ne_zero]
  constructor
  · intro hne
    by_cases hex : ∃ C : GridDiagram N, C.Le D ∧ diagramRowWeight C = m
    · obtain ⟨C, hC, hwt⟩ := hex
      exact (Finset.card_pos.mpr
        ⟨C, Finset.mem_filter.mpr ⟨mem_galeSubdiagrams_iff.mpr hC, hwt⟩⟩).ne'
    · exact absurd (ite_eq_right hex) hne
  · intro hne
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter, mem_galeSubdiagrams_iff] at hC
    rw [ite_eq_left ⟨C, hC.1, hC.2⟩]
    exact one_ne_zero

/-- When every part satisfies `α i ≤ n`, `skylineMinPoly α` coincides with
`minPoly (skylineGrid α)`. -/
theorem skylineMinPoly_eq_minPoly_skylineGrid_of_le {n : ℕ} {α : Fin n → ℕ}
    (hle : ∀ i : Fin n, α i ≤ n) :
    skylineMinPoly α = minPoly (skylineGrid α) := by
  ext m
  have hcast := Fin.castLE_injective (le_skylineGridSize_left α)
  have hmin_coeff : (skylineMinPoly α).coeff m =
      (minPoly (fullSkylineGrid α)).coeff
        (m.mapDomain (Fin.castLE (le_skylineGridSize_left α))) := by
    rw [← rename_castLE_skylineMinPoly α, coeff_rename_mapDomain _ hcast]
  have hmax_coeff : (maxPoly (skylineGrid α)).coeff m =
      (maxPoly (fullSkylineGrid α)).coeff
        (m.mapDomain (Fin.castLE (le_skylineGridSize_left α))) := by
    rw [← skylineMaxPoly_eq_maxPoly_skylineGrid_of_le hle, ← rename_castLE_skylineMaxPoly α,
      coeff_rename_mapDomain _ hcast]
  rw [hmin_coeff]
  by_cases hm : m ∈ (maxPoly (skylineGrid α)).support
  · have hm_full : m.mapDomain (Fin.castLE (le_skylineGridSize_left α)) ∈
        (minPoly (fullSkylineGrid α)).support := by
      rw [mem_support_minPoly_iff_mem_support_maxPoly, mem_support_iff, ← hmax_coeff]
      exact mem_support_iff.mp hm
    rw [coeff_minPoly_eq_one_of_mem_support _ hm_full,
      coeff_minPoly_eq_one_of_mem_support _
        ((mem_support_minPoly_iff_mem_support_maxPoly _ _).mpr hm)]
  · have hm_not_full : m.mapDomain (Fin.castLE (le_skylineGridSize_left α)) ∉
        (minPoly (fullSkylineGrid α)).support := by
      rw [mem_support_minPoly_iff_mem_support_maxPoly, mem_support_iff, ← hmax_coeff,
        ← mem_support_iff]
      exact hm
    rw [notMem_support_iff.mp hm_not_full,
      notMem_support_iff.mp (mt (mem_support_minPoly_iff_mem_support_maxPoly _ _).mp hm)]

/-- Total box count of `fullSkylineGrid α` equals `∑ i : Fin n, α i`. -/
theorem sum_card_fullSkylineGrid_eq_sum {n : ℕ} (α : Fin n → ℕ) :
    ∑ j : Fin (skylineGridSize α), (fullSkylineGrid α j).card = ∑ i : Fin n, α i := by
  rw [← diagramRowWeight_degree, diagramRowWeight_fullSkylineGrid, Finsupp.degree_eq_sum]
  let emb : Fin n ↪ Fin (skylineGridSize α) :=
    ⟨Fin.castLE (le_skylineGridSize_left α), Fin.castLE_injective (le_skylineGridSize_left α)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ padComposition_apply_of_lt α i.isLt
  · intro j _ hj
    have hge : n ≤ j.val := by
      by_contra hlt; push Not at hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    exact padComposition_apply_of_ge α hge

/-- `skylineMaxPoly α` is homogeneous of degree `∑ i : Fin n, α i`. -/
theorem skylineMaxPoly_isHomogeneous {n : ℕ} (α : Fin n → ℕ) :
    (skylineMaxPoly α).IsHomogeneous (∑ i : Fin n, α i) := by
  have hsum_full := sum_card_fullSkylineGrid_eq_sum α
  intro m hm
  have hcast := Fin.castLE_injective (le_skylineGridSize_left α)
  have hm_supp : m.mapDomain (Fin.castLE (le_skylineGridSize_left α)) ∈
      (maxPoly (fullSkylineGrid α)).support := by
    rw [mem_support_iff, ← rename_castLE_skylineMaxPoly α, coeff_rename_mapDomain _ hcast]
    exact hm
  have hhom := maxPoly_isHomogeneous (fullSkylineGrid α) (mem_support_iff.mp hm_supp)
  have hdeg :
      (Finsupp.weight (1 : Fin (skylineGridSize α) → ℕ))
          (m.mapDomain (Fin.castLE (le_skylineGridSize_left α))) =
        (Finsupp.weight (1 : Fin n → ℕ)) m := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp)
  exact hdeg.symm.trans (hhom.trans hsum_full)

/-- By Brändén–Huh's matroid basis theorem and product closure of Lorentzian polynomials,
`skylineMaxPoly α` over `ℝ` is Lorentzian of degree `∑ i : Fin n, α i` for every composition
`α : Fin n → ℕ`. -/
theorem isLorentzian_map_skylineMaxPoly {n : ℕ} (α : Fin n → ℕ) :
    ((skylineMaxPoly α).map (Int.castRingHom ℝ)).IsLorentzian (∑ i : Fin n, α i) := by
  rw [map_skylineMaxPoly_eq_prod_basisGenPoly ℝ α, ← sum_card_skylineColumn α,
    ← Fin.sum_univ_eq_sum_range]
  have hdeg : ∑ j : Fin (Finset.univ.sup α),
      (Matroid.lowerSchubertMatroid (skylineColumn α j.val)).rank =
      ∑ j : Fin (Finset.univ.sup α), (skylineColumn α j.val).card :=
    Finset.sum_congr rfl fun j _ ↦ Matroid.lowerSchubertMatroid_rank (skylineColumn α j.val)
  rw [← hdeg]
  exact Matroid.isLorentzian_finset_prod_basisGenPoly Finset.univ
    (fun j : Fin (Finset.univ.sup α) ↦ Matroid.lowerSchubertMatroid (skylineColumn α j.val))

end SkylineBoundsFin

/-! ### Section 3: Adjacent Row Swaps and Key-Polynomial Padding Stability -/

section RowSwapsAndPadding

/-- Exchange rows `strand r` and `strandSucc r` in every column of a grid diagram `D`. -/
def swapRows {n : ℕ} (r : Fin (n - 1)) (D : GridDiagram n) : GridDiagram n :=
  fun j ↦ (D j).image (transposition r)

theorem swapRows_def {n : ℕ} (r : Fin (n - 1)) (D : GridDiagram n) :
    swapRows r D = fun j ↦ (D j).image (transposition r) := rfl

@[simp, grind =]
theorem mem_swapRows_iff {n : ℕ} (r : Fin (n - 1)) (D : GridDiagram n) (j i : Fin n) :
    i ∈ swapRows r D j ↔ transposition r i ∈ D j := by
  rw [swapRows_def, Finset.mem_image]
  refine ⟨fun ⟨k, hk, hki⟩ ↦ ?_, fun hi ↦ ⟨transposition r i, hi, ?_⟩⟩
  · rw [← hki, transposition_eq_swap, Equiv.swap_apply_self]; exact hk
  · rw [transposition_eq_swap, Equiv.swap_apply_self]

/-- `swapRows r` is an involution on `GridDiagram n`. -/
@[simp]
theorem swapRows_swapRows {n : ℕ} (r : Fin (n - 1)) (D : GridDiagram n) :
    swapRows r (swapRows r D) = D := by
  ext j i
  simp [transposition_eq_swap]

/-- Applying `swapRows r` to `skylineGrid α` yields `skylineGrid (KeyPolynomial.adjSwap α r)`. -/
theorem swapRows_skylineGrid {n : ℕ} (r : Fin (n - 1)) (α : Fin n → ℕ) :
    swapRows r (skylineGrid α) = skylineGrid (KeyPolynomial.adjSwap α r) := by
  ext j i
  rw [mem_swapRows_iff, mem_skylineGrid_iff, mem_skylineGrid_iff, KeyPolynomial.adjSwap_apply]

private lemma rename_castLE_isobaricDemazure (R : Type*) [CommRing R] {n N : ℕ} (h : n ≤ N)
    (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    rename (Fin.castLE h) (KeyPolynomial.isobaricDemazure R r f) =
      KeyPolynomial.isobaricDemazure R (Fin.castLE (Nat.sub_le_sub_right h 1) r)
        (rename (Fin.castLE h) f) := by
  set r' : Fin (N - 1) := Fin.castLE (Nat.sub_le_sub_right h 1) r
  symm
  rw [KeyPolynomial.isobaricDemazure_eq_iff]
  have hmul := congrArg (rename (Fin.castLE h)) (KeyPolynomial.mul_isobaricDemazure (R := R) r f)
  have hs1 : Fin.castLE h (strand r) = strand r' := Fin.ext (by simp [r', Fin.val_castLE])
  have hs2 : Fin.castLE h (strandSucc r) = strandSucc r' := Fin.ext (by simp [r', Fin.val_castLE])
  have htr : (transposition r' ∘ Fin.castLE h : Fin n → Fin N) =
      Fin.castLE h ∘ transposition r := funext fun k ↦ Fin.ext <| by
    simp only [Function.comp_apply, Fin.val_castLE, val_transposition_apply, r']
  rw [map_mul, map_sub, map_sub, map_mul, map_mul, rename_X, rename_X, rename_rename, hs1, hs2,
    ← htr, ← rename_rename] at hmul
  exact hmul

/-- Zero-padding stability of `KeyPolynomial.keyPolynomial`: evaluating `keyPolynomial R` at the
zero-padded composition `padComposition α` equals `rename (Fin.castLE ...)` of
`keyPolynomial R α`. -/
theorem keyPolynomial_padComposition_eq_rename (R : Type*) [CommRing R] {n : ℕ}
    (α : Fin n → ℕ) :
    KeyPolynomial.keyPolynomial R (padComposition α) =
      rename (Fin.castLE (le_skylineGridSize_left α)) (KeyPolynomial.keyPolynomial R α) := by
  let N := skylineGridSize α
  have hpad_general : ∀ β : Fin n → ℕ,
      KeyPolynomial.keyPolynomial R
          (fun i : Fin N ↦ if h : i.val < n then β ⟨i.val, h⟩ else 0) =
        rename (Fin.castLE (le_skylineGridSize_left α)) (KeyPolynomial.keyPolynomial R β) := by
    suffices hmain : ∀ (m : ℕ) (β : Fin n → ℕ),
        KeyPolynomial.compInvCount β = m →
        KeyPolynomial.keyPolynomial R
            (fun i : Fin N ↦ if h : i.val < n then β ⟨i.val, h⟩ else 0) =
          rename (Fin.castLE (le_skylineGridSize_left α)) (KeyPolynomial.keyPolynomial R β) from
      fun β ↦ hmain (KeyPolynomial.compInvCount β) β rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro β hm
      let padβ : Fin N → ℕ := fun i ↦ if h : i.val < n then β ⟨i.val, h⟩ else 0
      by_cases h0 : KeyPolynomial.compInvCount β = 0
      · have hanti : Antitone β := (KeyPolynomial.compInvCount_eq_zero_iff_antitone β).mp h0
        have hanti_pad : Antitone padβ := fun i j hij ↦ by
          by_cases hj : j.val < n
          · have hi_lt : i.val < n := lt_of_le_of_lt (Fin.le_def.mp hij) hj
            simp only [padβ, hi_lt, hj, ↓reduceDIte]
            exact hanti (Fin.le_def.mpr (Fin.le_def.mp hij))
          · simp only [padβ, hj, ↓reduceDIte]; exact Nat.zero_le _
        rw [KeyPolynomial.keyPolynomial_of_antitone hanti_pad,
          KeyPolynomial.keyPolynomial_of_antitone hanti,
          KeyPolynomial.compMonomial_eq_prod_X_pow, KeyPolynomial.compMonomial_eq_prod_X_pow,
          map_prod]
        let emb : Fin n ↪ Fin N :=
          ⟨Fin.castLE (le_skylineGridSize_left α),
            Fin.castLE_injective (le_skylineGridSize_left α)⟩
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.prod_map]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [emb, padβ, i.isLt, map_pow, rename_X]
        · intro j _ hnot
          have hj_ge : n ≤ j.val := by
            by_contra hlt; push Not at hlt
            exact hnot (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [padβ, not_lt_of_ge hj_ge]
      · obtain ⟨r, hr⟩ := KeyPolynomial.exists_ascent_of_not_antitone
          (mt (KeyPolynomial.compInvCount_eq_zero_iff_antitone β).mpr h0)
        let hn := le_skylineGridSize_left α
        let r' : Fin (N - 1) := Fin.castLE (Nat.sub_le_sub_right hn 1) r
        have h1 : (strand r').val < n := by
          rw [val_strand, Fin.val_castLE]
          exact Nat.lt_of_succ_lt (by have := r.isLt; omega)
        have h2 : (strandSucc r').val < n := by
          rw [val_strandSucc, Fin.val_castLE]
          have := r.isLt; omega
        have hr_pad : padβ (strand r') < padβ (strandSucc r') := by
          simp only [padβ, h1, h2, ↓reduceDIte]
          have hs1 : (⟨(strand r').val, h1⟩ : Fin n) = strand r :=
            Fin.ext (by simp [val_strand, r', Fin.val_castLE])
          have hs2 : (⟨(strandSucc r').val, h2⟩ : Fin n) = strandSucc r :=
            Fin.ext (by simp [val_strandSucc, r', Fin.val_castLE])
          rwa [hs1, hs2]
        have hswap_pad : KeyPolynomial.adjSwap padβ r' =
            fun i : Fin N ↦ if h : i.val < n then KeyPolynomial.adjSwap β r ⟨i.val, h⟩ else 0 := by
          ext i
          rw [KeyPolynomial.adjSwap_apply]
          by_cases hi : i.val < n
          · have htr_lt : (transposition r' i).val < n := by
              simp only [val_transposition_apply, r', Fin.val_castLE]
              have := r.isLt
              split_ifs <;> omega
            simp only [padβ, hi, htr_lt, ↓reduceDIte, KeyPolynomial.adjSwap_apply]
            congr 1; apply Fin.ext
            simp only [val_transposition_apply, r', Fin.val_castLE]
          · have htr_ge : ¬ (transposition r' i).val < n := by
              simp only [val_transposition_apply, r', Fin.val_castLE]
              have := r.isLt
              split_ifs <;> omega
            simp [padβ, hi, htr_ge]
        have hcr : KeyPolynomial.compInvCount (KeyPolynomial.adjSwap β r) < m :=
          hm ▸ Nat.lt_of_succ_le (KeyPolynomial.compInvCount_adjSwap_of_lt hr).le
        rw [KeyPolynomial.keyPolynomial_eq_isobaricDemazure_of_lt hr_pad, hswap_pad,
          ih _ hcr _ rfl, KeyPolynomial.keyPolynomial_eq_isobaricDemazure_of_lt hr,
          rename_castLE_isobaricDemazure]
  exact hpad_general α

end RowSwapsAndPadding

/-! ### Section 4: Northwest and Percentage-Avoiding Diagrams and Magyar's Orthodontia -/

section NorthwestAndPercentageAvoiding

/-- An $n \times n$ grid diagram `D` is **northwest** (V. Reiner and M. Shimozono, *J. Combin.
Theory Ser. A* **82** (1998), 1–73, §2; P. Magyar, *Comment. Math. Helv.* **73** (1998), 603–636)
if whenever cells `(i₁, j₂)` and `(i₂, j₁)` with `i₁ < i₂` and `j₁ < j₂` both belong to `D`, the
northwest corner `(i₁, j₁)` also belongs to `D`. -/
def GridDiagram.IsNorthwest {n : ℕ} (D : GridDiagram n) : Prop :=
  ∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ → i₁ ∈ D j₁

theorem GridDiagram.isNorthwest_def {n : ℕ} (D : GridDiagram n) :
    D.IsNorthwest =
      ∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ → i₁ ∈ D j₁ := rfl

theorem GridDiagram.isNorthwest_iff {n : ℕ} {D : GridDiagram n} :
    D.IsNorthwest ↔
      ∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ → i₁ ∈ D j₁ := Iff.rfl

/-- Computable decidability of `GridDiagram.IsNorthwest`. -/
instance GridDiagram.instDecidablePredIsNorthwest {n : ℕ} :
    DecidablePred (GridDiagram.IsNorthwest (n := n)) :=
  fun D ↦ inferInstanceAs
    (Decidable (∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ → i₁ ∈ D j₁))

/-- An $n \times n$ grid diagram `D` is **percentage-avoiding** (P. Magyar, *Adv. Math.* **134**
(1998), 328–366, §1.2; V. Reiner and M. Shimozono, *J. Combin. Theory Ser. A* **82** (1998),
1–73, §2) if whenever cells `(i₁, j₂)` and `(i₂, j₁)` with `i₁ < i₂` and `j₁ < j₂` both belong to
`D`, at least one of `(i₁, j₁)` or `(i₂, j₂)` also belongs to `D` (forbidding the $2 \times 2$
percentage subconfiguration). -/
def GridDiagram.IsPercentageAvoiding {n : ℕ} (D : GridDiagram n) : Prop :=
  ∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ →
    i₁ ∈ D j₁ ∨ i₂ ∈ D j₂

theorem GridDiagram.isPercentageAvoiding_def {n : ℕ} (D : GridDiagram n) :
    D.IsPercentageAvoiding =
      ∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ →
        i₁ ∈ D j₁ ∨ i₂ ∈ D j₂ := rfl

theorem GridDiagram.isPercentageAvoiding_iff {n : ℕ} {D : GridDiagram n} :
    D.IsPercentageAvoiding ↔
      ∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ →
        i₁ ∈ D j₁ ∨ i₂ ∈ D j₂ := Iff.rfl

/-- Computable decidability of `GridDiagram.IsPercentageAvoiding`. -/
instance GridDiagram.instDecidablePredIsPercentageAvoiding {n : ℕ} :
    DecidablePred (GridDiagram.IsPercentageAvoiding (n := n)) :=
  fun D ↦ inferInstanceAs
    (Decidable (∀ ⦃i₁ i₂ j₁ j₂ : Fin n⦄, i₁ < i₂ → j₁ < j₂ → i₁ ∈ D j₂ → i₂ ∈ D j₁ →
      i₁ ∈ D j₁ ∨ i₂ ∈ D j₂))

/-- Every northwest grid diagram is percentage-avoiding. -/
theorem GridDiagram.IsNorthwest.isPercentageAvoiding {n : ℕ} {D : GridDiagram n}
    (hD : D.IsNorthwest) : D.IsPercentageAvoiding :=
  fun _ _ _ _ hi hj h12 h21 ↦ Or.inl (hD hi hj h12 h21)

/-- Every Rothe diagram `rotheDiagram w` is northwest. -/
@[simp]
theorem isNorthwest_rotheDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rotheDiagram w).IsNorthwest := by
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  rw [mem_rotheDiagram_iff] at h12 h21 ⊢
  exact ⟨hj.trans h12.1, hi.trans h21.2⟩

/-- Every Rothe diagram `rotheDiagram w` is percentage-avoiding. -/
@[simp]
theorem isPercentageAvoiding_rotheDiagram {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (rotheDiagram w).IsPercentageAvoiding :=
  (isNorthwest_rotheDiagram w).isPercentageAvoiding

/-- Every skyline grid diagram `skylineGrid α` is northwest. -/
@[simp]
theorem isNorthwest_skylineGrid {n : ℕ} (α : Fin n → ℕ) : (skylineGrid α).IsNorthwest :=
  fun _ _ _ _ _ hj h12 _ ↦ skylineGrid_anti α hj.le h12

/-- Every skyline grid diagram `skylineGrid α` is percentage-avoiding. -/
@[simp]
theorem isPercentageAvoiding_skylineGrid {n : ℕ} (α : Fin n → ℕ) :
    (skylineGrid α).IsPercentageAvoiding :=
  (isNorthwest_skylineGrid α).isPercentageAvoiding

/-- Every un-truncated padded skyline grid diagram `fullSkylineGrid α` is northwest. -/
@[simp]
theorem isNorthwest_fullSkylineGrid {n : ℕ} (α : Fin n → ℕ) :
    (fullSkylineGrid α).IsNorthwest :=
  isNorthwest_skylineGrid (padComposition α)

/-- Every un-truncated padded skyline grid diagram `fullSkylineGrid α` is percentage-avoiding. -/
@[simp]
theorem isPercentageAvoiding_fullSkylineGrid {n : ℕ} (α : Fin n → ℕ) :
    (fullSkylineGrid α).IsPercentageAvoiding :=
  (isNorthwest_fullSkylineGrid α).isPercentageAvoiding

private lemma transposition_lt_of_lt_of_ne_strand {n : ℕ} (r : Fin (n - 1)) {i₁ i₂ : Fin n}
    (hi : i₁ < i₂) (hne : ¬ (i₁ = strand r ∧ i₂ = strandSucc r)) :
    transposition r i₁ < transposition r i₂ := by
  have hne' : ¬ (i₁.val = r.val ∧ i₂.val = r.val + 1) := fun ⟨h1, h2⟩ ↦
    hne ⟨Fin.ext (by simpa [val_strand] using h1), Fin.ext (by simpa [val_strandSucc] using h2)⟩
  rw [Fin.lt_def, val_transposition_apply, val_transposition_apply]
  have hi' : i₁.val < i₂.val := hi
  split_ifs <;> omega

/-- Forward Demazure row-swap preservation: if `D` is percentage-avoiding and every column
containing `strandSucc r` also contains `strand r`, then `swapRows r D` is percentage-avoiding. -/
theorem GridDiagram.IsPercentageAvoiding.swapRows_of_strandSucc_imp_strand {n : ℕ}
    {D : GridDiagram n} (hPA : D.IsPercentageAvoiding) {r : Fin (n - 1)}
    (hD : ∀ j : Fin n, strandSucc r ∈ D j → strand r ∈ D j) :
    (swapRows r D).IsPercentageAvoiding := by
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  rw [mem_swapRows_iff] at h12 h21 ⊢
  rw [mem_swapRows_iff]
  by_cases hpair : i₁ = strand r ∧ i₂ = strandSucc r
  · rcases hpair with ⟨rfl, rfl⟩
    rw [transposition_apply_strand] at h12
    rw [transposition_apply_strandSucc]
    exact Or.inr (hD j₂ h12)
  · exact hPA (transposition_lt_of_lt_of_ne_strand r hi hpair) hj h12 h21

/-- Ascending orthodontia row-swap preservation for percentage-avoiding diagrams: if `D` is
percentage-avoiding and every column containing `strand r` also contains `strandSucc r`, then
`swapRows r D` is percentage-avoiding. -/
theorem GridDiagram.IsPercentageAvoiding.swapRows_of_strand_imp_strandSucc {n : ℕ}
    {D : GridDiagram n} (hPA : D.IsPercentageAvoiding) {r : Fin (n - 1)}
    (hD : ∀ j : Fin n, strand r ∈ D j → strandSucc r ∈ D j) :
    (swapRows r D).IsPercentageAvoiding := by
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  rw [mem_swapRows_iff] at h12 h21 ⊢
  rw [mem_swapRows_iff]
  by_cases hpair : i₁ = strand r ∧ i₂ = strandSucc r
  · rcases hpair with ⟨rfl, rfl⟩
    rw [transposition_apply_strandSucc] at h21
    rw [transposition_apply_strand]
    exact Or.inl (hD j₁ h21)
  · exact hPA (transposition_lt_of_lt_of_ne_strand r hi hpair) hj h12 h21

/-- Ascending orthodontia row-swap preservation for northwest diagrams: if `D` is northwest and
every column containing `strand r` also contains `strandSucc r`, then `swapRows r D` is northwest.
-/
theorem GridDiagram.IsNorthwest.swapRows_of_strand_imp_strandSucc {n : ℕ} {D : GridDiagram n}
    (hNW : D.IsNorthwest) {r : Fin (n - 1)}
    (hD : ∀ j : Fin n, strand r ∈ D j → strandSucc r ∈ D j) :
    (swapRows r D).IsNorthwest := by
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  rw [mem_swapRows_iff] at h12 h21 ⊢
  by_cases hpair : i₁ = strand r ∧ i₂ = strandSucc r
  · rcases hpair with ⟨rfl, rfl⟩
    rw [transposition_apply_strandSucc] at h21
    rw [transposition_apply_strand]
    exact hD j₁ h21
  · exact hNW (transposition_lt_of_lt_of_ne_strand r hi hpair) hj h12 h21

/-- Replacing any column `j₀` of a northwest diagram by `∅` preserves `GridDiagram.IsNorthwest`. -/
theorem GridDiagram.IsNorthwest.update_empty {n : ℕ} {D : GridDiagram n} (hNW : D.IsNorthwest)
    (j₀ : Fin n) : GridDiagram.IsNorthwest (Function.update D j₀ ∅) := by
  classical
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  have hj₂ : j₂ ≠ j₀ := fun h ↦ by subst h; simp at h12
  have hj₁ : j₁ ≠ j₀ := fun h ↦ by subst h; simp at h21
  rw [Function.update_of_ne hj₂] at h12
  rw [Function.update_of_ne hj₁] at h21 ⊢
  exact hNW hi hj h12 h21

/-- Replacing any column `j₀` of a percentage-avoiding diagram by `∅` preserves
`GridDiagram.IsPercentageAvoiding`. -/
theorem GridDiagram.IsPercentageAvoiding.update_empty {n : ℕ} {D : GridDiagram n}
    (hPA : D.IsPercentageAvoiding) (j₀ : Fin n) :
    GridDiagram.IsPercentageAvoiding (Function.update D j₀ ∅) := by
  classical
  intro i₁ i₂ j₁ j₂ hi hj h12 h21
  have hj₂ : j₂ ≠ j₀ := fun h ↦ by subst h; simp at h12
  have hj₁ : j₁ ≠ j₀ := fun h ↦ by subst h; simp at h21
  rw [Function.update_of_ne hj₂] at h12
  rw [Function.update_of_ne hj₁] at h21 ⊢
  rw [Function.update_of_ne hj₂]
  exact hPA hi hj h12 h21

/-- **Magyar's Orthodontia Step** (P. Magyar, *Adv. Math.* **134** (1998), §1.2; V. Reiner and
M. Shimozono, *J. Combin. Theory Ser. A* **82** (1998), Proposition 5): if `D` is a
percentage-avoiding grid diagram having at least one nonempty column and no nonempty lower-set
column, then there exists an adjacent transposition index `r : Fin (n - 1)` such that every column
containing `strand r` also contains `strandSucc r`, some column contains `strandSucc r` without
`strand r`, and `swapRows r D` remains percentage-avoiding. -/
theorem GridDiagram.IsPercentageAvoiding.exists_orthodontia_step {n : ℕ} {D : GridDiagram n}
    (hPA : D.IsPercentageAvoiding)
    (hnot_lower : ∀ j : Fin n, (D j).Nonempty → ¬ IsLowerSet (D j : Set (Fin n)))
    (hne : ∃ j : Fin n, (D j).Nonempty) :
    ∃ r : Fin (n - 1),
      (∀ j : Fin n, strand r ∈ D j → strandSucc r ∈ D j) ∧
      (∃ j₀ : Fin n, strand r ∉ D j₀ ∧ strandSucc r ∈ D j₀) ∧
      (swapRows r D).IsPercentageAvoiding := by
  let cols : Finset (Fin n) := Finset.univ.filter fun j ↦ (D j).Nonempty
  have hcols : cols.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ := cols.min' hcols
  have hj₀_ne : (D j₀).Nonempty := (Finset.mem_filter.mp (Finset.min'_mem cols hcols)).2
  have hred_ne : (reducedColumn (D j₀)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have heq : D j₀ = initialPrefixFinset (D j₀) := by
      simpa [hemp] using (initialPrefixFinset_union_reducedColumn (D j₀)).symm
    have hlow : IsLowerSet (D j₀ : Set (Fin n)) := by
      rw [heq]; exact isLowerSet_initialPrefixFinset (D j₀)
    exact hnot_lower j₀ hj₀_ne hlow
  obtain ⟨b, hb⟩ := hred_ne
  obtain ⟨_, a, hab, ha_not⟩ := mem_reducedColumn_iff.mp hb
  let above : Finset (Fin n) := (D j₀).filter fun x ↦ a < x
  have habove : above.Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨(mem_reducedColumn_iff.mp hb).1, hab⟩⟩
  let m := above.min' habove
  obtain ⟨hm_mem, ham⟩ := Finset.mem_filter.mp (Finset.min'_mem above habove)
  have hm_pos : 0 < m.val := lt_of_le_of_lt (Nat.zero_le a.val) ham
  let r : Fin (n - 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
  have hsucc : strandSucc r = m := Fin.ext (by simp [r, val_strandSucc]; omega)
  have hstr_not : strand r ∉ D j₀ := fun hmem ↦ by
    rcases lt_trichotomy (strand r) a with hlt | heq_a | hgt
    · have h1 : (strand r).val < a.val := hlt
      have h2 : a.val < m.val := ham
      simp only [r, val_strand] at h1
      omega
    · exact ha_not (heq_a ▸ hmem)
    · have hle := Finset.min'_le above (strand r) (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
      have h3 : m.val ≤ (strand r).val := hle
      simp only [r, val_strand] at h3
      omega
  have hall : ∀ j : Fin n, strand r ∈ D j → strandSucc r ∈ D j := fun j hj ↦ by
    have hj_ne : (D j).Nonempty := ⟨strand r, hj⟩
    have hj₀_le : j₀ ≤ j :=
      Finset.min'_le cols j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩)
    have hj_ne_j₀ : j₀ ≠ j := fun h ↦ hstr_not (h ▸ hj)
    have hlt_j : j₀ < j := lt_of_le_of_ne hj₀_le hj_ne_j₀
    have hlt_r : strand r < strandSucc r := by
      rw [Fin.lt_def, val_strand, val_strandSucc]; omega
    rcases hPA hlt_r hlt_j hj (hsucc ▸ hm_mem) with hcontra | hok
    · exact absurd hcontra hstr_not
    · exact hok
  exact ⟨r, hall, ⟨j₀, hstr_not, hsucc ▸ hm_mem⟩, hPA.swapRows_of_strand_imp_strandSucc hall⟩

/-- Separation witness on `Fin 2`: `D = ![{0}, {0, 1}]` is northwest and satisfies
`∀ j, 1 ∈ D j → 0 ∈ D j`, whereas `swapRows 0 D = ![{1}, {0, 1}]` is percentage-avoiding but not
northwest. -/
theorem isPercentageAvoiding_and_not_isNorthwest_witness :
    let D : GridDiagram 2 := ![{0}, {0, 1}]
    D.IsNorthwest ∧ (swapRows 0 D).IsPercentageAvoiding ∧ ¬ (swapRows 0 D).IsNorthwest := by
  intro D
  have hnw : D.IsNorthwest := by decide
  have hs0 : strand (0 : Fin (2 - 1)) = (0 : Fin 2) := Fin.ext (by simp [val_strand])
  have hs1 : strandSucc (0 : Fin (2 - 1)) = (1 : Fin 2) := Fin.ext (by simp [val_strandSucc])
  have hdom : ∀ j : Fin 2, strandSucc (0 : Fin (2 - 1)) ∈ D j → strand 0 ∈ D j := fun j hj ↦ by
    rw [hs1] at hj; rw [hs0]
    fin_cases j <;> simp [D] at hj ⊢
  refine ⟨hnw, hnw.isPercentageAvoiding.swapRows_of_strandSucc_imp_strand hdom, fun hnot ↦ ?_⟩
  have htr0 : transposition (0 : Fin (2 - 1)) (0 : Fin 2) = 1 :=
    Fin.ext (by simp [val_transposition_apply])
  have htr1 : transposition (0 : Fin (2 - 1)) (1 : Fin 2) = 0 :=
    Fin.ext (by simp [val_transposition_apply])
  have h01 : (0 : Fin 2) ∈ swapRows 0 D 1 := by rw [mem_swapRows_iff, htr0]; simp [D]
  have h10 : (1 : Fin 2) ∈ swapRows 0 D 0 := by rw [mem_swapRows_iff, htr1]; simp [D]
  have h00 := hnot (by decide : (0 : Fin 2) < 1) (by decide : (0 : Fin 2) < 1) h01 h10
  rw [mem_swapRows_iff, htr0] at h00
  simp [D] at h00

/-- Negative non-tautology witness on `Fin 2`: `![{1}, {0}]` is not percentage-avoiding (and hence
not northwest). -/
theorem not_isPercentageAvoiding_finTwo_witness :
    ¬ (GridDiagram.IsPercentageAvoiding (![({1} : Finset (Fin 2)), {0}] : GridDiagram 2)) := by
  decide

end NorthwestAndPercentageAvoiding

end FlaggedWeyl
