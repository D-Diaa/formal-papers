module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.Graded.Multilinear
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import TauCeti.RingTheory.NovikovSeries.Valuation

/-!
# Curved Filtered `A∞`-Algebras, Novikov Obstructions, and Graded Splitting

This module develops curved filtered `A∞`-algebras over Novikov rings
`Λ = TauCeti.NovikovSeries R H N`, the leading-term minimal-valuation obstruction criterion for
bounding cochains, and direct-sum splitting of degree-indexed extended obstruction spaces:

1. **Novikov-series leading-term nonvanishing and closed filtration sums**: perturbations in
   `NovikovSeries.periodFiltration R N C` above the period of a nonzero monomial (or the order of
   a nonzero series) preserve the leading coefficient and prevent cancellation, and closedness of
   `periodFiltration R N C` passes filtration bounds to convergent `HasSum` limits.
2. **Curved filtered `A∞`-algebras and bounding cochains**: `TauCeti.CurvedFilteredAInfinityAlgebra`
   packages an internally `ℤ`-graded topological `Λ`-module equipped with a separated closed
   real-indexed filtration compatible with `periodFiltration` scalar multiplication and multilinear
   operations `m k` of degree `2 - k` (including degree-`2` curvature `m 0`) satisfying the
   Koszul-signed curved Stasheff `A∞`-identities (`stasheffTerm`, `m_aInfinity`, `m_one_curvature`,
   `m_one_m_one_eq_zero_of_m_zero_eq_zero`) and respecting the filtration for `k ≥ 1`. We define
   `mcTerm`, `IsPositiveValuation`, `HasMaurerCartanSum`, `mcCurvature`, `IsBoundingCochain`,
   `IsUnobstructed`, and `IsObstructed`, using explicit `HasSum` convergence to avoid totalized
   `tsum = 0` defaults.
3. **Leading-term obstruction criteria**: for any continuous `Λ`-linear coordinate functional
   `π : A →ₗ[Λ] Λ`, if `π (m 0 Fin.elim0)` has a nonzero leading monomial `r e^h` whose error term
   and all positive-valuation higher-arity contributions `π (mcTerm k b)` (`k ≥ 1`) lie in
   `periodFiltration R N C` for some `C > N h`, then every convergent Maurer--Cartan sum has
   nonzero `h`-coefficient `r` under `π`, forcing `𝒜.IsObstructed`. We specialize this to
   filtration-shift bounds `min C_err (N h + δ)` and filtration-preserving functionals with
   `N h ≤ 0`, and connect it to `NovikovSeries.periodValuation`.
4. **Graded extended obstruction space splitting**: for a `ℤ`-graded `S`-module family `C` and
   degree-indexed free generators `(P, deg)`, `GradedExtendedPiece S C deg j` models
   `C j × ({p : P // deg p = j} →₀ S)`. The inclusion `C j →ₗ[S] GradedExtendedPiece S C deg j` is
   surjective (over `[Nontrivial S]`) if and only if no generator has degree `j`, in which case
   `gradedExtendedPieceEquivOfForallNe` provides the canonical linear equivalence with `C j`
   (specialized at `j = 2` in `gradedExtendedPieceTwoEquiv`).
5. **Two-degree curved algebras and nontrivial witnesses**: over arbitrary `[CommRing R]` and
   `[AddCommMonoid H]`, `twoDegreeGrading`, `twoDegreeFiltration`, and `twoDegreeCurvedAlgebra`
   equip `Λ × Λ` with a reusable curved filtered `A∞`-algebra structure concentrated in degrees
   `1` and `2`. Over `Λ₀ = NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)` this yields an unobstructed
   uncurved algebra, an obstructed curved algebra with nonzero `m 1`, and a curved yet unobstructed
   algebra where `m 0 ≠ 0` is canceled by a positive-valuation bounding cochain (demonstrating
   sharpness of the valuation-shift hypothesis).

## Main declarations

- `TauCeti.NovikovSeries.coeff_eq_of_sub_mem_periodFiltration`,
  `TauCeti.NovikovSeries.coeff_add_eq_of_mem_periodFiltration`,
  `TauCeti.NovikovSeries.coeff_single_add_of_mem_periodFiltration`,
  `TauCeti.NovikovSeries.ne_zero_of_sub_single_mem_periodFiltration`,
  `TauCeti.NovikovSeries.ne_zero_of_add_mem_periodFiltration`,
  `TauCeti.NovikovSeries.hasSum_mem_periodFiltration`,
  `TauCeti.NovikovSeries.sub_single_mem_periodFiltration_of_hasSum`,
  `TauCeti.NovikovSeries.coeff_eq_of_hasSum_tail_mem_periodFiltration`,
  `TauCeti.NovikovSeries.periodValuation_eq_single_of_hasSum_tail_mem_periodFiltration`.
- `TauCeti.stasheffTerm`, `TauCeti.CurvedFilteredAInfinityAlgebra`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.curvature`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.m_one_curvature`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.m_one_m_one_eq_zero_of_m_zero_eq_zero`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.mcTerm`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.IsPositiveValuation`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.HasMaurerCartanSum`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.mcCurvature`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.IsBoundingCochain`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.IsUnobstructed`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.IsObstructed`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.isUnobstructed_of_m_zero_eq_zero`.
- `TauCeti.CurvedFilteredAInfinityAlgebra.HasMaurerCartanSum.map_coeff_eq_of_leading_term`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.isObstructed_of_leading_term`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.isObstructed_of_filtration_shift`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.isObstructed_of_nonpos_period_leading_term`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.HasMaurerCartanSum.map_periodValuation_eq`.
- `TauCeti.GradedExtendedPiece`, `TauCeti.gradedExtendedPieceFst`,
  `TauCeti.gradedExtendedPieceInl`, `TauCeti.gradedExtendedPieceGen`,
  `TauCeti.gradedExtendedPieceCoord`, `TauCeti.gradedExtendedPieceEquivOfForallNe`,
  `TauCeti.gradedExtendedPieceTwoEquiv`,
  `TauCeti.not_surjective_gradedExtendedPieceInl_of_exists`,
  `TauCeti.surjective_gradedExtendedPieceInl_iff`.
- `TauCeti.twoDegreeGrading`, `TauCeti.isClosed_twoDegreeGrading_piece_one`,
  `TauCeti.twoDegreeFiltration`, `TauCeti.hasBasis_nhds_zero_twoDegreeFiltration`,
  `TauCeti.twoDegreeCurvedAlgebra`, `TauCeti.hasMaurerCartanSum_twoDegreeCurvedAlgebra`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.exists_nontrivial_unobstructed`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.exists_nontrivial_obstructed`,
  `TauCeti.CurvedFilteredAInfinityAlgebra.exists_nontrivial_curved_unobstructed`.
-/

@[expose] public section

open scoped Topology

namespace TauCeti

universe uR uH uA uS uC uP

/-! ### 1. Novikov-series leading-term nonvanishing and closed filtration sums -/

private theorem hasSum_mem_of_isClosed_addSubgroup {M ι : Type*} [AddCommGroup M]
    [TopologicalSpace M] {S : AddSubgroup M} (hS : IsClosed (S : Set M))
    {f : ι → M} {s : M} (hf : HasSum f s) (hmem : ∀ i, f i ∈ S) : s ∈ S :=
  hS.mem_of_tendsto hf (Filter.Eventually.of_forall fun _ ↦ S.sum_mem fun i _ ↦ hmem i)

private theorem hasSum_mem_of_isClosed_submodule {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] {S : Submodule R M} (hS : IsClosed (S : Set M))
    {f : ι → M} {s : M} (hf : HasSum f s) (hmem : ∀ i, f i ∈ S) : s ∈ S :=
  hS.mem_of_tendsto hf (Filter.Eventually.of_forall fun _ ↦ S.sum_mem fun i _ ↦ hmem i)

private theorem hasSum_succ_sub_zero {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] {f : ℕ → M} {s : M} (hf : HasSum f s) :
    HasSum (fun k : ℕ ↦ f (k + 1)) (s - f 0) := by
  have hsum : HasSum f ((s - f 0) + ∑ i ∈ Finset.range 1, f i) := by
    simpa only [Finset.sum_range_one, sub_add_cancel] using hf
  exact (hasSum_nat_add_iff 1).2 hsum

namespace NovikovSeries

section LeadingTermCoeff

variable {R H : Type*} [AddGroup R] [AddZeroClass H] {N : H →+ ℝ}

/-- If two Novikov series differ by an element of `periodFiltration R N C`, then their
coefficients coincide at every exponent of period strictly below `C`. -/
theorem coeff_eq_of_sub_mem_periodFiltration {a b : NovikovSeries R H N} {C : ℝ} {h : H}
    (hab : b - a ∈ periodFiltration R N C) (hh : N h < C) : b.coeff h = a.coeff h :=
  sub_eq_zero.mp (mem_periodFiltration.1 hab h hh)

/-- Adding a perturbation in `periodFiltration R N C` does not change coefficients at exponents
of period strictly below `C`. -/
theorem coeff_add_eq_of_mem_periodFiltration {u v : NovikovSeries R H N} {C : ℝ} {h : H}
    (hv : v ∈ periodFiltration R N C) (hh : N h < C) : (u + v).coeff h = u.coeff h := by
  rw [coeff_add, mem_periodFiltration.1 hv h hh, add_zero]

/-- Adding a perturbation in `periodFiltration R N C` with `N h < C` to the monomial `single h r`
leaves its `h`-coefficient equal to `r`. -/
theorem coeff_single_add_of_mem_periodFiltration {v : NovikovSeries R H N} {C : ℝ} {h : H} {r : R}
    (hv : v ∈ periodFiltration R N C) (hh : N h < C) : (single h r + v).coeff h = r := by
  rw [coeff_add_eq_of_mem_periodFiltration hv hh, coeff_single_same]

/-- A Novikov series differing from a nonzero monomial `single h r` by an element of
`periodFiltration R N C` with `N h < C` is nonzero. -/
theorem ne_zero_of_sub_single_mem_periodFiltration {a : NovikovSeries R H N} {C : ℝ} {h : H} {r : R}
    (hr : r ≠ 0) (hh : N h < C) (ha : a - single h r ∈ periodFiltration R N C) : a ≠ 0 := by
  intro ha0
  apply hr
  have hcoeff := coeff_eq_of_sub_mem_periodFiltration ha hh
  rw [ha0, coeff_zero, coeff_single_same] at hcoeff
  exact hcoeff.symm

/-- Adding a perturbation in `periodFiltration R N C` strictly above the order of a nonzero
Novikov series `u` cannot cancel `u`. -/
theorem ne_zero_of_add_mem_periodFiltration {u v : NovikovSeries R H N} {C : ℝ}
    (hu : u ≠ 0) (hv : v ∈ periodFiltration R N C) (hC : u.order < C) : u + v ≠ 0 := by
  obtain ⟨h, hh, hNh⟩ := exists_coeff_ne_zero_and_period_eq_order hu
  intro huv
  apply hh
  have hcoeff : (u + v).coeff h = u.coeff h :=
    coeff_add_eq_of_mem_periodFiltration hv (hNh.symm ▸ hC)
  rw [huv, coeff_zero] at hcoeff
  exact hcoeff.symm

end LeadingTermCoeff

section InfiniteSum

variable {R H : Type*} [AddCommGroup R] [AddZeroClass H] {N : H →+ ℝ}

/-- The period-filtration subgroup `periodFiltration R N C` is closed under convergent `HasSum`
series. -/
theorem hasSum_mem_periodFiltration {ι : Type*} {f : ι → NovikovSeries R H N}
    {s : NovikovSeries R H N} {C : ℝ} (hf : HasSum f s)
    (hmem : ∀ i, f i ∈ periodFiltration R N C) : s ∈ periodFiltration R N C :=
  hasSum_mem_of_isClosed_addSubgroup (isClosed_periodFiltration C) hf hmem

/-- If `HasSum f s`, `f 0 - single h r ∈ periodFiltration R N C`, and all higher terms `f k`
(`k ≥ 1`) lie in `periodFiltration R N C`, then `s - single h r ∈ periodFiltration R N C`. -/
theorem sub_single_mem_periodFiltration_of_hasSum {f : ℕ → NovikovSeries R H N}
    {s : NovikovSeries R H N} {C : ℝ} {h : H} {r : R} (hf : HasSum f s)
    (h0 : f 0 - single h r ∈ periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → f k ∈ periodFiltration R N C) :
    s - single h r ∈ periodFiltration R N C := by
  have hrem : s - f 0 ∈ periodFiltration R N C :=
    hasSum_mem_periodFiltration (hasSum_succ_sub_zero hf) fun k ↦
      htail (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hdecomp : s - single h r = (s - f 0) + (f 0 - single h r) := by abel
  rw [hdecomp]
  exact add_mem hrem h0

/-- Under a leading monomial `single h r` at `k = 0` and tail terms in `periodFiltration R N C`
with `N h < C`, a convergent series `HasSum f s` retains coefficient `r` at `h`. -/
theorem coeff_eq_of_hasSum_tail_mem_periodFiltration {f : ℕ → NovikovSeries R H N}
    {s : NovikovSeries R H N} {C : ℝ} {h : H} {r : R} (hf : HasSum f s) (hh : N h < C)
    (h0 : f 0 - single h r ∈ periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → f k ∈ periodFiltration R N C) : s.coeff h = r := by
  have hsub := sub_single_mem_periodFiltration_of_hasSum hf h0 htail
  simpa only [coeff_single_same] using coeff_eq_of_sub_mem_periodFiltration hsub hh

end InfiniteSum

section ValuationBridge

variable {R H : Type*} [Ring R] [Nontrivial R] [AddMonoid H]
  [NoZeroDivisors (AddMonoidAlgebra R H)] (N : H →+ ℝ)

/-- When the group ring `R[H]` has no zero divisors, a convergent series whose `0`-th term has
nonzero leading monomial `single h r` and whose error and tail terms lie in `periodFiltration R N C`
(`N h < C`) has `periodValuation` equal to `ofAdd (-N h)`. -/
theorem periodValuation_eq_single_of_hasSum_tail_mem_periodFiltration
    {f : ℕ → NovikovSeries R H N} {s : NovikovSeries R H N} {C : ℝ} {h : H} {r : R}
    (hr : r ≠ 0) (hf : HasSum f s) (hh : N h < C)
    (h0 : f 0 - single h r ∈ periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → f k ∈ periodFiltration R N C) :
    periodValuation N s = ↑(Multiplicative.ofAdd (-N h)) := by
  have hsub := sub_single_mem_periodFiltration_of_hasSum hf h0 htail
  have hne : (single h r : NovikovSeries R H N) ≠ 0 := single_eq_zero_iff.not.2 hr
  have hord : (single h r : NovikovSeries R H N).order < C := by rwa [order_single hr]
  rw [periodValuation_eq_of_sub_mem_periodFiltration N hne hord hsub,
    periodValuation_single N h hr]

end ValuationBridge

end NovikovSeries

/-! ### 2. Curved filtered `A∞`-algebras and bounding cochains -/

/-- The `(r, s, t)` Koszul-signed curved Stasheff summand
`(-1)^{∑_{i < r} (d_i - 1)} m_{r + 1 + t}(x_0, …, m_s(x_r, …, x_{r + s - 1}), …, x_{n - 1})`
when `r + s + t = n`, and `0` otherwise. -/
def stasheffTerm {Λ A : Type*} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    (m : ∀ k : ℕ, MultilinearMap (RingHom.id Λ) (fun _ : Fin k ↦ A) A)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → A) (r s t : ℕ) : A :=
  if h : r + s + t = n then
    (∑ i : Fin r, (d ⟨i.1, by omega⟩ - 1)).negOnePow •
      m (r + 1 + t)
        (Fin.append
          (Fin.append (fun i : Fin r ↦ x ⟨i.1, by omega⟩)
            (fun _ : Fin 1 ↦ m s fun j : Fin s ↦ x ⟨r + j.1, by omega⟩))
          (fun k : Fin t ↦ x ⟨r + s + k.1, by omega⟩))
  else 0

/-- Definitional formula for `stasheffTerm`. -/
theorem stasheffTerm_def {Λ A : Type*} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    (m : ∀ k : ℕ, MultilinearMap (RingHom.id Λ) (fun _ : Fin k ↦ A) A)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → A) (r s t : ℕ) :
    stasheffTerm m d x r s t =
      if h : r + s + t = n then
        (∑ i : Fin r, (d ⟨i.1, by omega⟩ - 1)).negOnePow •
          m (r + 1 + t)
            (Fin.append
              (Fin.append (fun i : Fin r ↦ x ⟨i.1, by omega⟩)
                (fun _ : Fin 1 ↦ m s fun j : Fin s ↦ x ⟨r + j.1, by omega⟩))
              (fun k : Fin t ↦ x ⟨r + s + k.1, by omega⟩))
      else 0 := rfl

/-- `stasheffTerm` vanishes whenever `r + s + t ≠ n`. -/
@[simp]
theorem stasheffTerm_of_ne {Λ A : Type*} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    (m : ∀ k : ℕ, MultilinearMap (RingHom.id Λ) (fun _ : Fin k ↦ A) A)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → A) {r s t : ℕ} (h : r + s + t ≠ n) :
    stasheffTerm m d x r s t = 0 := by
  simp only [stasheffTerm_def, h, ↓reduceDIte]

/-- Evaluation of `stasheffTerm` when `r + s + t = n`. -/
theorem stasheffTerm_of_eq {Λ A : Type*} [CommRing Λ] [AddCommGroup A] [Module Λ A]
    (m : ∀ k : ℕ, MultilinearMap (RingHom.id Λ) (fun _ : Fin k ↦ A) A)
    {n : ℕ} (d : Fin n → ℤ) (x : Fin n → A) {r s t : ℕ} (h : r + s + t = n) :
    stasheffTerm m d x r s t =
      (∑ i : Fin r, (d ⟨i.1, by omega⟩ - 1)).negOnePow •
        m (r + 1 + t)
          (Fin.append
            (Fin.append (fun i : Fin r ↦ x ⟨i.1, by omega⟩)
              (fun _ : Fin 1 ↦ m s fun j : Fin s ↦ x ⟨r + j.1, by omega⟩))
            (fun k : Fin t ↦ x ⟨r + s + k.1, by omega⟩)) := by
  simp only [stasheffTerm_def, h, ↓reduceDIte]

private theorem fin_append_zero_one_zero {α : Type*} (u : Fin 0 → α) (v : Fin 1 → α)
    (w : Fin 0 → α) : Fin.append (Fin.append u v) w = v := by
  ext i
  have hi : i = Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1)) := Fin.ext (by omega)
  have hi0 : (0 : Fin 1) = i := Fin.ext (by omega)
  calc Fin.append (Fin.append u v) w i
      = Fin.append (Fin.append u v) w (Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 1))) := congrArg _ hi
    _ = v 0 := by rw [Fin.append_left, Fin.append_right]
    _ = v i := congrArg v hi0

/-- A **curved filtered `A∞`-algebra** over the Novikov ring `Λ = NovikovSeries R H N` on a
topological `Λ`-module `A`.

It records an internal `ℤ`-grading, a separated closed decreasing real-indexed filtration compatible
with the Novikov period filtration, and `Λ`-multilinear operations `m k` of degree `2 - k`
(including the degree-`2` curvature `m 0`) satisfying the Koszul-signed curved Stasheff
`A∞`-relations in all arities `n : ℕ` and respecting the filtration in all positive arities
`k ≥ 1`. -/
structure CurvedFilteredAInfinityAlgebra
    (R : Type uR) (H : Type uH) [CommRing R] [AddCommMonoid H] (N : H →+ ℝ)
    (A : Type uA) [AddCommGroup A] [Module (NovikovSeries R H N) A] [TopologicalSpace A] where
  /-- The internal cohomological `ℤ`-grading on `A`. -/
  grading : InternalGrading (NovikovSeries R H N) A ℤ
  /-- The real-indexed decreasing energy/valuation filtration on `A`. -/
  filtration : ℝ → AddSubgroup A
  /-- Higher filtration indices yield smaller additive subgroups. -/
  filtration_antitone : Antitone filtration
  /-- Scalar multiplication by `NovikovSeries R H N` adds filtration levels. -/
  filtration_smul : ∀ {r s : ℝ} {c : NovikovSeries R H N} {x : A},
    c ∈ NovikovSeries.periodFiltration R N r → x ∈ filtration s → c • x ∈ filtration (r + s)
  /-- Every filtration subgroup is closed in the topology of `A`. -/
  filtration_isClosed : ∀ C : ℝ, IsClosed (filtration C : Set A)
  /-- The filtration is separated: an element belonging to every level vanishes. -/
  filtration_separated : ∀ x : A, (∀ C : ℝ, x ∈ filtration C) → x = 0
  /-- The `k`-ary `NovikovSeries`-multilinear operation `m k`, with `m 0` encoding curvature. -/
  m : ∀ k : ℕ, MultilinearMap (RingHom.id (NovikovSeries R H N)) (fun _ : Fin k ↦ A) A
  /-- Each operation `m k` is homogeneous of cohomological degree `2 - k`. -/
  m_degree : ∀ k : ℕ,
    MultilinearMap.IsHomogeneous (m k) (fun _ ↦ grading.piece) grading.piece (2 - (k : ℤ))
  /-- For `k ≥ 1`, `m k` is filtered: inputs of levels `r i` map into level `∑ i, r i`. -/
  m_filtration : ∀ (k : ℕ), 0 < k → ∀ (r : Fin k → ℝ) (x : Fin k → A),
    (∀ i, x i ∈ filtration (r i)) → m k x ∈ filtration (∑ i, r i)
  /-- Koszul-signed curved Stasheff `A∞`-identities across all arities `n : ℕ`. -/
  m_aInfinity : ∀ (n : ℕ) (d : Fin n → ℤ) (x : Fin n → A),
    (∀ i : Fin n, x i ∈ grading.piece (d i)) →
    ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
      stasheffTerm m d x r s t = 0

namespace CurvedFilteredAInfinityAlgebra

section Basic

variable {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}
  {A : Type uA} [AddCommGroup A] [Module (NovikovSeries R H N) A] [TopologicalSpace A]

/-- Two curved filtered `A∞`-algebras on the same carrier agree when their gradings, filtrations,
and operations agree. -/
@[ext]
theorem ext {𝒜 ℬ : CurvedFilteredAInfinityAlgebra R H N A}
    (hgrad : 𝒜.grading = ℬ.grading) (hfilt : 𝒜.filtration = ℬ.filtration)
    (hm : 𝒜.m = ℬ.m) : 𝒜 = ℬ := by
  cases 𝒜; cases ℬ
  simp only at hgrad hfilt hm
  subst hgrad; subst hfilt; subst hm
  rfl

variable (𝒜 : CurvedFilteredAInfinityAlgebra R H N A)

/-- The curvature element `m₀(∅) ∈ A` of a curved filtered `A∞`-algebra. -/
def curvature : A := 𝒜.m 0 Fin.elim0

/-- Definitional formula for `curvature`. -/
theorem curvature_def : 𝒜.curvature = 𝒜.m 0 Fin.elim0 := rfl

/-- The curvature element lies in cohomological degree `2`. -/
theorem curvature_mem_piece_two : 𝒜.curvature ∈ 𝒜.grading.piece 2 := by
  have h := (𝒜.m_degree 0).map_mem Fin.elim0 Fin.elim0 fun i ↦ i.elim0
  rw [curvature_def]
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, sub_zero, zero_add] using h

/-- Arity-`0` Stasheff identity: the unary operation `m 1` annihilates the curvature `m 0`. -/
@[simp]
theorem m_one_curvature : 𝒜.m 1 (fun _ ↦ 𝒜.curvature) = 0 := by
  have h := 𝒜.m_aInfinity 0 Fin.elim0 Fin.elim0 fun i ↦ i.elim0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [stasheffTerm_of_eq (r := 0) (s := 0) (t := 0) _ _ _ rfl, fin_append_zero_one_zero] at h
  simp only [Fin.sum_univ_zero, Int.negOnePow_zero, one_smul] at h
  convert h using 2
  funext _
  rw [curvature_def]
  congr 1

/-- Arity-`1` Stasheff identity in the uncurved case: when `m 0 Fin.elim0 = 0`, `m 1` squares to
zero on every element of `A`. -/
theorem m_one_m_one_eq_zero_of_m_zero_eq_zero (hm0 : 𝒜.m 0 Fin.elim0 = 0) (x : A) :
    𝒜.m 1 (fun _ ↦ 𝒜.m 1 (fun _ ↦ x)) = 0 := by
  have hm0_all : ∀ f : Fin 0 → A, 𝒜.m 0 f = 0 := fun f ↦ by
    rw [Subsingleton.elim f Fin.elim0]
    exact hm0
  have hupd : ∀ (a z : A), Function.update (fun _ : Fin 1 ↦ a) 0 z = fun _ ↦ z :=
    fun _ _ ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, Function.update_self]
  let d₁ : A →ₗ[NovikovSeries R H N] A :=
    { toFun := fun a ↦ 𝒜.m 1 (fun _ ↦ a)
      map_add' := fun a b ↦ by
        have hm := (𝒜.m 1).map_update_add (fun _ ↦ a) 0 a b
        rwa [hupd, hupd, hupd] at hm
      map_smul' := fun c a ↦ by
        have hm := (𝒜.m 1).map_update_smul (fun _ ↦ a) 0 c a
        rwa [hupd, hupd] at hm }
  have hhom : d₁.comp d₁ = 0 := by
    refine 𝒜.grading.linearMap_ext fun p a ha ↦ ?_
    have h := 𝒜.m_aInfinity 1 (fun _ ↦ p) (fun _ ↦ a) (fun _ ↦ ha)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    have hne000 : (0 : ℕ) + 0 + 0 ≠ 1 := by decide
    have hne011 : (0 : ℕ) + 1 + 1 ≠ 1 := by decide
    have hne101 : (1 : ℕ) + 0 + 1 ≠ 1 := by decide
    have hne110 : (1 : ℕ) + 1 + 0 ≠ 1 := by decide
    have hne111 : (1 : ℕ) + 1 + 1 ≠ 1 := by decide
    rw [stasheffTerm_of_ne _ _ _ hne000, stasheffTerm_of_ne _ _ _ hne011,
      stasheffTerm_of_ne _ _ _ hne101, stasheffTerm_of_ne _ _ _ hne110,
      stasheffTerm_of_ne _ _ _ hne111] at h
    have h001 : stasheffTerm 𝒜.m (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ a) 0 0 1 = 0 := by
      rw [stasheffTerm_of_eq (r := 0) (s := 0) (t := 1) _ _ _ rfl]
      have hcoord : (Fin.append (Fin.append (fun _ : Fin 0 ↦ a)
          (fun _ : Fin 1 ↦ 𝒜.m 0 fun _ : Fin 0 ↦ a)) (fun _ : Fin 1 ↦ a))
            (Fin.castAdd 1 (Fin.natAdd 0 (0 : Fin 1))) = 0 := by
        rw [Fin.append_left, Fin.append_right, hm0_all]
      rw [(𝒜.m 2).map_coord_zero _ hcoord, smul_zero]
    have h100 : stasheffTerm 𝒜.m (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ a) 1 0 0 = 0 := by
      rw [stasheffTerm_of_eq (r := 1) (s := 0) (t := 0) _ _ _ rfl]
      have hcoord : (Fin.append (Fin.append (fun _ : Fin 1 ↦ a)
          (fun _ : Fin 1 ↦ 𝒜.m 0 fun _ : Fin 0 ↦ a)) (fun _ : Fin 0 ↦ a))
            (Fin.castAdd 0 (Fin.natAdd 1 (0 : Fin 1))) = 0 := by
        rw [Fin.append_left, Fin.append_right, hm0_all]
      rw [(𝒜.m 2).map_coord_zero _ hcoord, smul_zero]
    have h010 : stasheffTerm 𝒜.m (fun _ : Fin 1 ↦ p) (fun _ : Fin 1 ↦ a) 0 1 0 =
        𝒜.m 1 (fun _ ↦ 𝒜.m 1 (fun _ ↦ a)) := by
      rw [stasheffTerm_of_eq (r := 0) (s := 1) (t := 0) _ _ _ rfl, fin_append_zero_one_zero]
      simp only [Fin.sum_univ_zero, Int.negOnePow_zero, one_smul]
    rw [h001, h100, h010] at h
    change 𝒜.m 1 (fun _ ↦ 𝒜.m 1 (fun _ ↦ a)) = 0
    simpa only [add_zero, zero_add] using h
  exact DFunLike.congr_fun hhom x

/-- The `k`-th Maurer--Cartan summand `m_k(b, …, b)` evaluated at `b : A`. -/
def mcTerm (k : ℕ) (b : A) : A := 𝒜.m k fun _ ↦ b

/-- Definitional unfolding of `mcTerm`. -/
theorem mcTerm_def (k : ℕ) (b : A) : 𝒜.mcTerm k b = 𝒜.m k (fun _ ↦ b) := rfl

/-- The arity-`0` Maurer--Cartan term is the curvature `m 0 Fin.elim0`, independent of `b`. -/
@[simp, grind =]
theorem mcTerm_zero (b : A) : 𝒜.mcTerm 0 b = 𝒜.m 0 Fin.elim0 := by
  rw [mcTerm_def]
  congr 1
  exact Subsingleton.elim _ _

/-- Every positive-arity Maurer--Cartan term vanishes at `b = 0`. -/
@[simp]
theorem mcTerm_zero_input {k : ℕ} (hk : 0 < k) : 𝒜.mcTerm k 0 = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact (𝒜.m k).map_zero

/-- For a degree-`1` element `b`, every Maurer--Cartan term `m_k(b, …, b)` lies in degree `2`
(`2 - k + k = 2`). -/
theorem mcTerm_mem_piece_two {b : A} (hb : b ∈ 𝒜.grading.piece 1) (k : ℕ) :
    𝒜.mcTerm k b ∈ 𝒜.grading.piece 2 := by
  have h := (𝒜.m_degree k).map_mem (fun _ ↦ (1 : ℤ)) (fun _ ↦ b) (fun _ ↦ hb)
  have hdeg : (∑ _i : Fin k, (1 : ℤ)) + (2 - (k : ℤ)) = 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
  rw [mcTerm_def]
  rwa [hdeg] at h

/-- For `k ≥ 1`, if `b` lies in filtration level `δ`, then `mcTerm k b` lies in level `k * δ`. -/
theorem mcTerm_mem_filtration {k : ℕ} (hk : 0 < k) {δ : ℝ} {b : A} (hb : b ∈ 𝒜.filtration δ) :
    𝒜.mcTerm k b ∈ 𝒜.filtration ((k : ℝ) * δ) := by
  have h := 𝒜.m_filtration k hk (fun _ ↦ δ) (fun _ ↦ b) (fun _ ↦ hb)
  rw [mcTerm_def]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- For `k ≥ 1` and `0 ≤ δ`, if `b ∈ filtration δ`, then `mcTerm k b ∈ filtration δ`. -/
theorem mcTerm_mem_filtration_of_nonneg {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 ≤ δ) {b : A}
    (hb : b ∈ 𝒜.filtration δ) : 𝒜.mcTerm k b ∈ 𝒜.filtration δ := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : δ ≤ (k : ℝ) * δ := by nlinarith
  exact 𝒜.filtration_antitone hle (𝒜.mcTerm_mem_filtration hk hb)

/-- An element `b : A` has **strictly positive valuation** if it lies in `𝒜.filtration δ` for some
strictly positive real cutoff `δ > 0`. -/
def IsPositiveValuation (b : A) : Prop := ∃ δ : ℝ, 0 < δ ∧ b ∈ 𝒜.filtration δ

/-- Definitional equality for `IsPositiveValuation`. -/
theorem isPositiveValuation_def (b : A) :
    𝒜.IsPositiveValuation b = (∃ δ : ℝ, 0 < δ ∧ b ∈ 𝒜.filtration δ) := rfl

/-- Characterization of `IsPositiveValuation`. -/
@[grind =]
theorem isPositiveValuation_iff {b : A} :
    𝒜.IsPositiveValuation b ↔ ∃ δ : ℝ, 0 < δ ∧ b ∈ 𝒜.filtration δ := Iff.rfl

/-- Zero always has strictly positive valuation. -/
@[simp, grind .]
theorem isPositiveValuation_zero : 𝒜.IsPositiveValuation 0 :=
  ⟨1, one_pos, zero_mem _⟩

/-- Scaling a nonnegative-filtration element by a strictly positive-period Novikov series produces
a positive-valuation element. -/
theorem isPositiveValuation_smul_of_pos {r : ℝ} (hr : 0 < r) {c : NovikovSeries R H N} {b : A}
    (hc : c ∈ NovikovSeries.periodFiltration R N r) (hb : b ∈ 𝒜.filtration 0) :
    𝒜.IsPositiveValuation (c • b) := by
  refine ⟨r, hr, ?_⟩
  simpa only [add_zero] using 𝒜.filtration_smul hc hb

/-- The proposition that the Maurer--Cartan series `∑_{k ≥ 0} m_k(b, …, b)` converges to `s`. -/
def HasMaurerCartanSum (b s : A) : Prop := HasSum (fun k : ℕ ↦ 𝒜.mcTerm k b) s

/-- Definitional equality for `HasMaurerCartanSum`. -/
theorem hasMaurerCartanSum_def (b s : A) :
    𝒜.HasMaurerCartanSum b s = HasSum (fun k : ℕ ↦ 𝒜.mcTerm k b) s := rfl

/-- Characterization of `HasMaurerCartanSum`. -/
@[grind =]
theorem hasMaurerCartanSum_iff {b s : A} :
    𝒜.HasMaurerCartanSum b s ↔ HasSum (fun k : ℕ ↦ 𝒜.mcTerm k b) s := Iff.rfl

/-- At `b = 0`, the Maurer--Cartan series converges to the curvature `m 0 Fin.elim0`. -/
theorem hasMaurerCartanSum_zero : 𝒜.HasMaurerCartanSum 0 (𝒜.m 0 Fin.elim0) := by
  rw [hasMaurerCartanSum_iff]
  have hsingle : HasSum (fun k : ℕ ↦ 𝒜.mcTerm k 0) (𝒜.mcTerm 0 0) :=
    hasSum_single 0 fun k hk ↦ 𝒜.mcTerm_zero_input (Nat.pos_of_ne_zero hk)
  rwa [mcTerm_zero] at hsingle

/-- The totalized Maurer--Cartan curvature sum `∑' k, m_k(b, …, b)`. Use `HasMaurerCartanSum` to
certify genuine convergence before invoking `mcCurvature`. -/
noncomputable def mcCurvature (b : A) : A := ∑' k : ℕ, 𝒜.mcTerm k b

/-- Definitional formula for `mcCurvature`. -/
theorem mcCurvature_def (b : A) : 𝒜.mcCurvature b = ∑' k : ℕ, 𝒜.mcTerm k b := rfl

/-- In a Hausdorff space, the Maurer--Cartan curvature of `0` is `m 0 Fin.elim0`. -/
@[simp]
theorem mcCurvature_zero [T2Space A] : 𝒜.mcCurvature 0 = 𝒜.m 0 Fin.elim0 :=
  𝒜.hasMaurerCartanSum_zero.tsum_eq

/-- A **bounding cochain** (Maurer--Cartan element) of `𝒜` is a degree-`1` element `b` of strictly
positive valuation whose Maurer--Cartan series converges to `0`. Requiring `HasMaurerCartanSum b 0`
explicitly rules out totalized non-convergent `tsum = 0` values. -/
def IsBoundingCochain (b : A) : Prop :=
  b ∈ 𝒜.grading.piece 1 ∧ 𝒜.IsPositiveValuation b ∧ 𝒜.HasMaurerCartanSum b 0

/-- Definitional equality for `IsBoundingCochain`. -/
theorem isBoundingCochain_def (b : A) :
    𝒜.IsBoundingCochain b =
      (b ∈ 𝒜.grading.piece 1 ∧ 𝒜.IsPositiveValuation b ∧ 𝒜.HasMaurerCartanSum b 0) := rfl

/-- Characterization of `IsBoundingCochain`. -/
@[grind =]
theorem isBoundingCochain_iff {b : A} :
    𝒜.IsBoundingCochain b ↔
      b ∈ 𝒜.grading.piece 1 ∧ 𝒜.IsPositiveValuation b ∧ 𝒜.HasMaurerCartanSum b 0 := Iff.rfl

/-- If the curvature `m 0 Fin.elim0` vanishes, then `0` is a bounding cochain. -/
theorem isBoundingCochain_zero_of_m_zero_eq_zero (hm0 : 𝒜.m 0 Fin.elim0 = 0) :
    𝒜.IsBoundingCochain 0 := by
  refine ⟨zero_mem _, 𝒜.isPositiveValuation_zero, ?_⟩
  simpa only [hm0] using 𝒜.hasMaurerCartanSum_zero

/-- In a Hausdorff space, `0` is a bounding cochain if and only if the curvature vanishes. -/
theorem isBoundingCochain_zero_iff [T2Space A] :
    𝒜.IsBoundingCochain 0 ↔ 𝒜.m 0 Fin.elim0 = 0 :=
  ⟨fun h0 ↦ (h0.2.2.unique 𝒜.hasMaurerCartanSum_zero).symm,
    𝒜.isBoundingCochain_zero_of_m_zero_eq_zero⟩

/-- A curved filtered `A∞`-algebra is **unobstructed** if it admits a bounding cochain. -/
def IsUnobstructed : Prop := ∃ b : A, 𝒜.IsBoundingCochain b

/-- Definitional equality for `IsUnobstructed`. -/
theorem isUnobstructed_def : 𝒜.IsUnobstructed = (∃ b : A, 𝒜.IsBoundingCochain b) := rfl

/-- Characterization of `IsUnobstructed`. -/
@[grind =]
theorem isUnobstructed_iff : 𝒜.IsUnobstructed ↔ ∃ b : A, 𝒜.IsBoundingCochain b := Iff.rfl

/-- An uncurved filtered `A∞`-algebra (`m 0 Fin.elim0 = 0`) is unobstructed (`b = 0`). -/
theorem isUnobstructed_of_m_zero_eq_zero (hm0 : 𝒜.m 0 Fin.elim0 = 0) : 𝒜.IsUnobstructed :=
  ⟨0, 𝒜.isBoundingCochain_zero_of_m_zero_eq_zero hm0⟩

/-- A curved filtered `A∞`-algebra is **obstructed** if it admits no bounding cochain. -/
def IsObstructed : Prop := ¬ 𝒜.IsUnobstructed

/-- Definitional equality for `IsObstructed`. -/
theorem isObstructed_def : 𝒜.IsObstructed = ¬ 𝒜.IsUnobstructed := rfl

/-- Characterization of `IsObstructed` as the negation of `IsUnobstructed`. -/
@[grind =]
theorem isObstructed_iff : 𝒜.IsObstructed ↔ ¬ 𝒜.IsUnobstructed := Iff.rfl

/-- Characterization of `IsObstructed` by nonexistence of bounding cochains. -/
theorem isObstructed_iff_forall_not_isBoundingCochain :
    𝒜.IsObstructed ↔ ∀ b : A, ¬ 𝒜.IsBoundingCochain b := by
  simp only [isObstructed_iff, isUnobstructed_iff, not_exists]

end Basic

section DotAPI

variable {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}
  {A : Type uA} [AddCommGroup A] [Module (NovikovSeries R H N) A] [TopologicalSpace A]
  {𝒜 : CurvedFilteredAInfinityAlgebra R H N A}

/-- Positive-valuation elements are closed under addition. -/
theorem IsPositiveValuation.add {a b : A} (ha : 𝒜.IsPositiveValuation a)
    (hb : 𝒜.IsPositiveValuation b) : 𝒜.IsPositiveValuation (a + b) := by
  obtain ⟨δ₁, hδ₁, ha'⟩ := ha
  obtain ⟨δ₂, hδ₂, hb'⟩ := hb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, add_mem ?_ ?_⟩
  · exact 𝒜.filtration_antitone (min_le_left _ _) ha'
  · exact 𝒜.filtration_antitone (min_le_right _ _) hb'

/-- Positive-valuation elements are closed under negation. -/
theorem IsPositiveValuation.neg {a : A} (ha : 𝒜.IsPositiveValuation a) :
    𝒜.IsPositiveValuation (-a) := by
  obtain ⟨δ, hδ, ha'⟩ := ha
  exact ⟨δ, hδ, neg_mem ha'⟩

/-- Positive-valuation elements are closed under subtraction. -/
theorem IsPositiveValuation.sub {a b : A} (ha : 𝒜.IsPositiveValuation a)
    (hb : 𝒜.IsPositiveValuation b) : 𝒜.IsPositiveValuation (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Scaling a positive-valuation element by a nonnegative-period Novikov series preserves positive
valuation. -/
theorem IsPositiveValuation.smul_of_mem_periodFiltration_zero {c : NovikovSeries R H N} {b : A}
    (hc : c ∈ NovikovSeries.periodFiltration R N 0) (hb : 𝒜.IsPositiveValuation b) :
    𝒜.IsPositiveValuation (c • b) := by
  obtain ⟨δ, hδ, hb'⟩ := hb
  refine ⟨δ, hδ, ?_⟩
  simpa only [zero_add] using 𝒜.filtration_smul hc hb'

/-- If the degree-`2` piece is closed and `b ∈ grading.piece 1`, then any convergent Maurer--Cartan
sum of `b` lies in degree `2`. -/
theorem HasMaurerCartanSum.mem_piece_two {b s : A} (hclosed : IsClosed (𝒜.grading.piece 2 : Set A))
    (hb : b ∈ 𝒜.grading.piece 1) (hs : 𝒜.HasMaurerCartanSum b s) : s ∈ 𝒜.grading.piece 2 :=
  hasSum_mem_of_isClosed_submodule hclosed hs fun k ↦ 𝒜.mcTerm_mem_piece_two hb k

/-- In a topological additive group, if `b ∈ filtration δ` with `0 ≤ δ` and the Maurer--Cartan
series of `b` converges to `s`, then `s - m 0 Fin.elim0 ∈ filtration δ`. -/
theorem HasMaurerCartanSum.sub_m_zero_mem_filtration [IsTopologicalAddGroup A]
    {δ : ℝ} (hδ : 0 ≤ δ) {b s : A} (hb : b ∈ 𝒜.filtration δ)
    (hs : 𝒜.HasMaurerCartanSum b s) : s - 𝒜.m 0 Fin.elim0 ∈ 𝒜.filtration δ := by
  have hshift : HasSum (fun k : ℕ ↦ 𝒜.mcTerm (k + 1) b) (s - 𝒜.m 0 Fin.elim0) := by
    simpa only [mcTerm_zero] using hasSum_succ_sub_zero hs
  exact hasSum_mem_of_isClosed_addSubgroup (𝒜.filtration_isClosed δ) hshift fun k ↦
    𝒜.mcTerm_mem_filtration_of_nonneg (Nat.succ_pos k) hδ hb

/-- When `HasMaurerCartanSum b s` holds in a Hausdorff space, `mcCurvature b = s`. -/
theorem HasMaurerCartanSum.mcCurvature_eq [T2Space A] {b s : A}
    (hs : 𝒜.HasMaurerCartanSum b s) : 𝒜.mcCurvature b = s :=
  hs.tsum_eq

/-- Every bounding cochain has cohomological degree `1`. -/
theorem IsBoundingCochain.mem_piece_one {b : A} (hb : 𝒜.IsBoundingCochain b) :
    b ∈ 𝒜.grading.piece 1 := hb.1

/-- Every bounding cochain has strictly positive valuation. -/
theorem IsBoundingCochain.isPositiveValuation {b : A} (hb : 𝒜.IsBoundingCochain b) :
    𝒜.IsPositiveValuation b := hb.2.1

/-- Every bounding cochain has Maurer--Cartan series converging to `0`. -/
theorem IsBoundingCochain.hasMaurerCartanSum {b : A} (hb : 𝒜.IsBoundingCochain b) :
    𝒜.HasMaurerCartanSum b 0 := hb.2.2

/-- In a Hausdorff space, every bounding cochain has vanishing `mcCurvature`. -/
theorem IsBoundingCochain.mcCurvature_eq_zero [T2Space A] {b : A} (hb : 𝒜.IsBoundingCochain b) :
    𝒜.mcCurvature b = 0 := hb.hasMaurerCartanSum.mcCurvature_eq

/-- An obstructed algebra necessarily has nonzero curvature `m 0 Fin.elim0 ≠ 0`. -/
theorem IsObstructed.m_zero_ne_zero (h : 𝒜.IsObstructed) : 𝒜.m 0 Fin.elim0 ≠ 0 :=
  fun hm0 ↦ h (𝒜.isUnobstructed_of_m_zero_eq_zero hm0)

end DotAPI

/-! ### 3. Leading-term / minimal-valuation obstruction criterion -/

section Obstruction

variable {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}
  {A : Type uA} [AddCommGroup A] [Module (NovikovSeries R H N) A] [TopologicalSpace A]
  {𝒜 : CurvedFilteredAInfinityAlgebra R H N A}

/-- Under a continuous `NovikovSeries`-linear functional `π`, if `π (m 0 Fin.elim0)` has leading
monomial `single h r` modulo `periodFiltration R N C` and every higher Maurer--Cartan term
`π (mcTerm k b)` (`k ≥ 1`) lies in `periodFiltration R N C`, then any convergent Maurer--Cartan
sum `s` satisfies `π s - single h r ∈ periodFiltration R N C`. -/
theorem HasMaurerCartanSum.map_sub_single_mem_periodFiltration_of_leading_term
    {π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N} (hπ : Continuous π)
    {b s : A} (hs : 𝒜.HasMaurerCartanSum b s) {h : H} {r : R} {C : ℝ}
    (h0 : π (𝒜.m 0 Fin.elim0) - NovikovSeries.single h r ∈ NovikovSeries.periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → π (𝒜.mcTerm k b) ∈ NovikovSeries.periodFiltration R N C) :
    π s - NovikovSeries.single h r ∈ NovikovSeries.periodFiltration R N C := by
  have hmap : HasSum (fun k : ℕ ↦ π (𝒜.mcTerm k b)) (π s) := hs.map π.toAddMonoidHom hπ
  refine NovikovSeries.sub_single_mem_periodFiltration_of_hasSum hmap ?_ htail
  simpa only [mcTerm_zero] using h0

/-- Under a continuous `NovikovSeries`-linear functional `π`, if `π (m 0 Fin.elim0)` has leading
monomial `single h r` modulo `periodFiltration R N C` with `N h < C` and all higher terms
`π (mcTerm k b)` (`k ≥ 1`) lie in `periodFiltration R N C`, then `(π s).coeff h = r` for every
convergent Maurer--Cartan sum `s`. -/
theorem HasMaurerCartanSum.map_coeff_eq_of_leading_term
    {π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N} (hπ : Continuous π)
    {b s : A} (hs : 𝒜.HasMaurerCartanSum b s) {h : H} {r : R} {C : ℝ} (hC : N h < C)
    (h0 : π (𝒜.m 0 Fin.elim0) - NovikovSeries.single h r ∈ NovikovSeries.periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → π (𝒜.mcTerm k b) ∈ NovikovSeries.periodFiltration R N C) :
    (π s).coeff h = r := by
  have hsub := hs.map_sub_single_mem_periodFiltration_of_leading_term hπ h0 htail
  simpa only [NovikovSeries.coeff_single_same] using
    NovikovSeries.coeff_eq_of_sub_mem_periodFiltration hsub hC

/-- When the leading coefficient `r` is nonzero, the leading-term hypotheses force `s ≠ 0` for
every convergent Maurer--Cartan sum `s`. -/
theorem HasMaurerCartanSum.ne_zero_of_leading_term
    {π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N} (hπ : Continuous π)
    {b s : A} (hs : 𝒜.HasMaurerCartanSum b s) {h : H} {r : R} (hr : r ≠ 0) {C : ℝ} (hC : N h < C)
    (h0 : π (𝒜.m 0 Fin.elim0) - NovikovSeries.single h r ∈ NovikovSeries.periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → π (𝒜.mcTerm k b) ∈ NovikovSeries.periodFiltration R N C) :
    s ≠ 0 := by
  intro hs0
  apply hr
  have hcoeff := hs.map_coeff_eq_of_leading_term hπ hC h0 htail
  rw [hs0, map_zero, NovikovSeries.coeff_zero] at hcoeff
  exact hcoeff.symm

/-- **Leading-Term Obstruction Theorem**: if there is a continuous `NovikovSeries`-linear
functional `π : A →ₗ[Λ] Λ` and a nonzero leading term `single h r` such that for every degree-`1`
positive-valuation element `b` there exists a cutoff `C > N h` placing both
`π (m 0 Fin.elim0) - single h r` and all `π (mcTerm k b)` (`k ≥ 1`) in `periodFiltration R N C`,
then `𝒜` is obstructed (`𝒜.IsObstructed`). -/
theorem isObstructed_of_leading_term
    (π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N) (hπ : Continuous π)
    {h : H} {r : R} (hr : r ≠ 0)
    (hbound : ∀ b : A, b ∈ 𝒜.grading.piece 1 → 𝒜.IsPositiveValuation b →
      ∃ C : ℝ, N h < C ∧
        π (𝒜.m 0 Fin.elim0) - NovikovSeries.single h r ∈ NovikovSeries.periodFiltration R N C ∧
        ∀ k : ℕ, 1 ≤ k → π (𝒜.mcTerm k b) ∈ NovikovSeries.periodFiltration R N C) :
    𝒜.IsObstructed := by
  rw [isObstructed_iff_forall_not_isBoundingCochain]
  intro b hb
  obtain ⟨C, hC, h0, htail⟩ := hbound b hb.mem_piece_one hb.isPositiveValuation
  exact hb.hasMaurerCartanSum.ne_zero_of_leading_term hπ hr hC h0 htail rfl

/-- **Filtration-Shift Obstruction Corollary**: if `π (m 0 Fin.elim0) = single h r + err` with
`r ≠ 0`, `err ∈ periodFiltration R N C_err` for `N h < C_err`, and for every `δ > 0`, every
`b ∈ grading.piece 1` with `b ∈ filtration δ`, and every `k ≥ 1` we have
`π (mcTerm k b) ∈ periodFiltration R N (min C_err (N h + δ))`, then `𝒜.IsObstructed`. -/
theorem isObstructed_of_filtration_shift
    (π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N) (hπ : Continuous π)
    {h : H} {r : R} (hr : r ≠ 0) {C_err : ℝ} (hC_err : N h < C_err)
    {err : NovikovSeries R H N} (herr : err ∈ NovikovSeries.periodFiltration R N C_err)
    (h0 : π (𝒜.m 0 Fin.elim0) = NovikovSeries.single h r + err)
    (hshift : ∀ (δ : ℝ), 0 < δ → ∀ b : A, b ∈ 𝒜.grading.piece 1 → b ∈ 𝒜.filtration δ →
      ∀ k : ℕ, 1 ≤ k →
        π (𝒜.mcTerm k b) ∈ NovikovSeries.periodFiltration R N (min C_err (N h + δ))) :
    𝒜.IsObstructed := by
  refine isObstructed_of_leading_term π hπ (h := h) hr fun b hb1 hbpos ↦ ?_
  obtain ⟨δ, hδ, hbδ⟩ := hbpos
  refine ⟨min C_err (N h + δ), lt_min hC_err (by linarith), ?_, hshift δ hδ b hb1 hbδ⟩
  rw [h0, add_sub_cancel_left]
  exact NovikovSeries.antitone_periodFiltration (min_le_left _ _) herr

/-- **Filtration-Preserving Obstruction Corollary**: if `π` is continuous and filtration-preserving,
`π (m 0 Fin.elim0) = single h r + err` with `r ≠ 0`, `N h ≤ 0`, and
`err ∈ periodFiltration R N C_err` for some `C_err > N h`, then `𝒜.IsObstructed`. -/
theorem isObstructed_of_nonpos_period_leading_term
    (π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N) (hπ : Continuous π)
    (hπfilt : ∀ C : ℝ, ∀ x : A, x ∈ 𝒜.filtration C → π x ∈ NovikovSeries.periodFiltration R N C)
    {h : H} (hNh : N h ≤ 0) {r : R} (hr : r ≠ 0) {C_err : ℝ} (hC_err : N h < C_err)
    {err : NovikovSeries R H N} (herr : err ∈ NovikovSeries.periodFiltration R N C_err)
    (h0 : π (𝒜.m 0 Fin.elim0) = NovikovSeries.single h r + err) :
    𝒜.IsObstructed := by
  refine isObstructed_of_filtration_shift π hπ hr hC_err herr h0 fun δ hδ b _ hbδ k hk ↦ ?_
  have hmc : 𝒜.mcTerm k b ∈ 𝒜.filtration δ :=
    𝒜.mcTerm_mem_filtration_of_nonneg hk hδ.le hbδ
  have hle : min C_err (N h + δ) ≤ δ := (min_le_right _ _).trans (by linarith)
  exact NovikovSeries.antitone_periodFiltration hle (hπfilt δ _ hmc)

/-- Valuation form of the leading-term criterion: when `R[H]` has no zero divisors, a convergent
Maurer--Cartan sum `s` under the leading-term hypotheses satisfies
`periodValuation N (π s) = ofAdd (-N h)`. -/
theorem HasMaurerCartanSum.map_periodValuation_eq
    [Nontrivial R] [NoZeroDivisors (AddMonoidAlgebra R H)]
    {π : A →ₗ[NovikovSeries R H N] NovikovSeries R H N} (hπ : Continuous π)
    {b s : A} (hs : 𝒜.HasMaurerCartanSum b s) {h : H} {r : R} (hr : r ≠ 0) {C : ℝ} (hC : N h < C)
    (h0 : π (𝒜.m 0 Fin.elim0) - NovikovSeries.single h r ∈ NovikovSeries.periodFiltration R N C)
    (htail : ∀ k : ℕ, 1 ≤ k → π (𝒜.mcTerm k b) ∈ NovikovSeries.periodFiltration R N C) :
    NovikovSeries.periodValuation N (π s) = ↑(Multiplicative.ofAdd (-N h)) := by
  have hmap : HasSum (fun k : ℕ ↦ π (𝒜.mcTerm k b)) (π s) := hs.map π.toAddMonoidHom hπ
  refine NovikovSeries.periodValuation_eq_single_of_hasSum_tail_mem_periodFiltration N hr hmap hC
    ?_ htail
  simpa only [mcTerm_zero] using h0

end Obstruction

end CurvedFilteredAInfinityAlgebra

/-! ### 4. Direct-sum graded obstruction space splitting -/

section GradedExtendedPiece

variable (S : Type uS) [Semiring S] (C : ℤ → Type uC)
  [∀ j, AddCommMonoid (C j)] [∀ j, Module S (C j)] {P : Type uP} (deg : P → ℤ)

/-- The degree-`j` summand `C j × ({p : P // deg p = j} →₀ S)` obtained by adjoining degree-indexed
free `S`-generators `p : P` with `deg p = j` to a `ℤ`-graded `S`-module family `C`. -/
abbrev GradedExtendedPiece (j : ℤ) : Type _ :=
  C j × ({p : P // deg p = j} →₀ S)

/-- Canonical `S`-linear projection `GradedExtendedPiece S C deg j →ₗ[S] C j`. -/
noncomputable def gradedExtendedPieceFst (j : ℤ) : GradedExtendedPiece S C deg j →ₗ[S] C j :=
  LinearMap.fst S (C j) ({p : P // deg p = j} →₀ S)

/-- Definitional formula for `gradedExtendedPieceFst`. -/
theorem gradedExtendedPieceFst_def (j : ℤ) :
    gradedExtendedPieceFst S C deg j = LinearMap.fst S (C j) ({p : P // deg p = j} →₀ S) := rfl

/-- Evaluation of `gradedExtendedPieceFst` on a pair. -/
@[simp, grind =]
theorem gradedExtendedPieceFst_apply (j : ℤ) (x : GradedExtendedPiece S C deg j) :
    gradedExtendedPieceFst S C deg j x = x.1 := rfl

/-- Canonical `S`-linear inclusion `C j →ₗ[S] GradedExtendedPiece S C deg j`. -/
noncomputable def gradedExtendedPieceInl (j : ℤ) : C j →ₗ[S] GradedExtendedPiece S C deg j :=
  LinearMap.inl S (C j) ({p : P // deg p = j} →₀ S)

/-- Definitional formula for `gradedExtendedPieceInl`. -/
theorem gradedExtendedPieceInl_def (j : ℤ) :
    gradedExtendedPieceInl S C deg j = LinearMap.inl S (C j) ({p : P // deg p = j} →₀ S) := rfl

/-- Evaluation of `gradedExtendedPieceInl`. -/
@[simp, grind =]
theorem gradedExtendedPieceInl_apply (j : ℤ) (c : C j) :
    gradedExtendedPieceInl S C deg j c = (c, 0) := rfl

/-- Composing the projection with the inclusion yields the identity on `C j`. -/
@[simp]
theorem gradedExtendedPieceFst_comp_inl (j : ℤ) :
    (gradedExtendedPieceFst S C deg j).comp (gradedExtendedPieceInl S C deg j) = LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

/-- The `S`-linear generator embedding sending `s : S` to `(0, s · p)` in degree `j`. -/
noncomputable def gradedExtendedPieceGen (j : ℤ) (p : P) (hp : deg p = j) :
    S →ₗ[S] GradedExtendedPiece S C deg j :=
  (LinearMap.inr S (C j) ({q : P // deg q = j} →₀ S)).comp (Finsupp.lsingle ⟨p, hp⟩)

/-- Evaluation of `gradedExtendedPieceGen`. -/
@[simp, grind =]
theorem gradedExtendedPieceGen_apply (j : ℤ) (p : P) (hp : deg p = j) (s : S) :
    gradedExtendedPieceGen S C deg j p hp s = (0, Finsupp.single ⟨p, hp⟩ s) := rfl

/-- The `S`-linear coordinate projection reading off the coefficient of a degree-`j` generator
`p : P`. -/
noncomputable def gradedExtendedPieceCoord (j : ℤ) (p : P) (hp : deg p = j) :
    GradedExtendedPiece S C deg j →ₗ[S] S :=
  (Finsupp.lapply ⟨p, hp⟩).comp (LinearMap.snd S (C j) ({q : P // deg q = j} →₀ S))

/-- Evaluation of `gradedExtendedPieceCoord`. -/
@[simp, grind =]
theorem gradedExtendedPieceCoord_apply (j : ℤ) (p : P) (hp : deg p = j)
    (x : GradedExtendedPiece S C deg j) :
    gradedExtendedPieceCoord S C deg j p hp x = x.2 ⟨p, hp⟩ := rfl

/-- Every generator coordinate vanishes on the image of `C j`. -/
@[simp]
theorem gradedExtendedPieceCoord_inl (j : ℤ) (p : P) (hp : deg p = j) (c : C j) :
    gradedExtendedPieceCoord S C deg j p hp (gradedExtendedPieceInl S C deg j c) = 0 := rfl

/-- Evaluating the `p`-coordinate on the `p`-generator embedding recovers the scalar. -/
theorem gradedExtendedPieceCoord_gen_same (j : ℤ) (p : P) (hp : deg p = j) (s : S) :
    gradedExtendedPieceCoord S C deg j p hp (gradedExtendedPieceGen S C deg j p hp s) = s := by
  simp only [gradedExtendedPieceCoord_apply, gradedExtendedPieceGen_apply, Finsupp.single_eq_same]

/-- Evaluating the `q`-coordinate on the `p`-generator embedding vanishes for `q ≠ p`. -/
theorem gradedExtendedPieceCoord_gen_of_ne (j : ℤ) {p q : P} (hp : deg p = j) (hq : deg q = j)
    (hpq : p ≠ q) (s : S) :
    gradedExtendedPieceCoord S C deg j q hq (gradedExtendedPieceGen S C deg j p hp s) = 0 := by
  simp only [gradedExtendedPieceCoord_apply, gradedExtendedPieceGen_apply]
  exact Finsupp.single_eq_of_ne (fun heq ↦ hpq (congrArg Subtype.val heq).symm)

/-- When no generator has degree `j`, the extended degree-`j` summand is canonically `S`-linearly
equivalent to `C j` via first-coordinate projection. -/
noncomputable def gradedExtendedPieceEquivOfForallNe {j : ℤ} (hdeg : ∀ p : P, deg p ≠ j) :
    GradedExtendedPiece S C deg j ≃ₗ[S] C j where
  toFun := Prod.fst
  invFun c := (c, 0)
  left_inv _ := Prod.ext rfl (Finsupp.ext fun ⟨p, hp⟩ ↦ (hdeg p hp).elim)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forward evaluation of `gradedExtendedPieceEquivOfForallNe`. -/
@[simp, grind =]
theorem gradedExtendedPieceEquivOfForallNe_apply {j : ℤ} (hdeg : ∀ p : P, deg p ≠ j)
    (x : GradedExtendedPiece S C deg j) :
    gradedExtendedPieceEquivOfForallNe S C deg hdeg x = x.1 := rfl

/-- Inverse evaluation of `gradedExtendedPieceEquivOfForallNe`. -/
@[simp, grind =]
theorem gradedExtendedPieceEquivOfForallNe_symm_apply {j : ℤ} (hdeg : ∀ p : P, deg p ≠ j)
    (c : C j) :
    (gradedExtendedPieceEquivOfForallNe S C deg hdeg).symm c = (c, 0) := rfl

/-- The underlying linear map of `gradedExtendedPieceEquivOfForallNe` is
`gradedExtendedPieceFst`. -/
@[simp]
theorem gradedExtendedPieceEquivOfForallNe_toLinearMap {j : ℤ} (hdeg : ∀ p : P, deg p ≠ j) :
    (gradedExtendedPieceEquivOfForallNe S C deg hdeg).toLinearMap =
      gradedExtendedPieceFst S C deg j := rfl

/-- The inverse linear map of `gradedExtendedPieceEquivOfForallNe` is
`gradedExtendedPieceInl`. -/
@[simp]
theorem gradedExtendedPieceEquivOfForallNe_symm_toLinearMap {j : ℤ} (hdeg : ∀ p : P, deg p ≠ j) :
    (gradedExtendedPieceEquivOfForallNe S C deg hdeg).symm.toLinearMap =
      gradedExtendedPieceInl S C deg j := rfl

/-- Degree-`2` obstruction space identification: when no generator has degree `2`, the extended
degree-`2` space identifies canonically with `C 2`. -/
noncomputable def gradedExtendedPieceTwoEquiv (hdeg : ∀ p : P, deg p ≠ 2) :
    GradedExtendedPiece S C deg 2 ≃ₗ[S] C 2 :=
  gradedExtendedPieceEquivOfForallNe S C deg hdeg

/-- Forward evaluation of `gradedExtendedPieceTwoEquiv`. -/
@[simp]
theorem gradedExtendedPieceTwoEquiv_apply (hdeg : ∀ p : P, deg p ≠ 2)
    (x : GradedExtendedPiece S C deg 2) :
    gradedExtendedPieceTwoEquiv S C deg hdeg x = x.1 := rfl

/-- Inverse evaluation of `gradedExtendedPieceTwoEquiv`. -/
@[simp]
theorem gradedExtendedPieceTwoEquiv_symm_apply (hdeg : ∀ p : P, deg p ≠ 2) (c : C 2) :
    (gradedExtendedPieceTwoEquiv S C deg hdeg).symm c = (c, 0) := rfl

/-- Converse non-surjectivity: over a nontrivial semiring `S`, if there exists a generator `p` of
degree `j`, then the inclusion `C j →ₗ[S] GradedExtendedPiece S C deg j` is not surjective. -/
theorem not_surjective_gradedExtendedPieceInl_of_exists [Nontrivial S] {j : ℤ}
    (hdeg : ∃ p : P, deg p = j) :
    ¬ Function.Surjective (gradedExtendedPieceInl S C deg j) := by
  obtain ⟨p, hp⟩ := hdeg
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (gradedExtendedPieceGen S C deg j p hp 1)
  have hval := congrArg (gradedExtendedPieceCoord S C deg j p hp) hc
  simp only [gradedExtendedPieceCoord_inl, gradedExtendedPieceCoord_gen_same] at hval
  exact zero_ne_one hval

/-- Over a nontrivial semiring `S`, the inclusion `C j →ₗ[S] GradedExtendedPiece S C deg j` is
surjective if and only if no generator has degree `j`. -/
theorem surjective_gradedExtendedPieceInl_iff [Nontrivial S] {j : ℤ} :
    Function.Surjective (gradedExtendedPieceInl S C deg j) ↔ ∀ p : P, deg p ≠ j := by
  constructor
  · intro hsurj p hp
    exact not_surjective_gradedExtendedPieceInl_of_exists S C deg ⟨p, hp⟩ hsurj
  · intro hdeg
    rw [← gradedExtendedPieceEquivOfForallNe_symm_toLinearMap S C deg hdeg]
    exact (gradedExtendedPieceEquivOfForallNe S C deg hdeg).symm.surjective

/-- Degree-`2` specialization of non-surjectivity: over a nontrivial semiring `S`, any degree-`2`
generator strictly enlarges the obstruction space beyond `C 2`. -/
theorem not_surjective_gradedExtendedPieceInl_two_of_exists [Nontrivial S]
    (hdeg : ∃ p : P, deg p = 2) :
    ¬ Function.Surjective (gradedExtendedPieceInl S C deg 2) :=
  not_surjective_gradedExtendedPieceInl_of_exists S C deg hdeg

end GradedExtendedPiece

/-! ### 5. Two-degree curved algebras and concrete `[Nontrivial]` witnesses -/

section TwoDegreeCurvedAlgebra

/-- Internal `ℤ`-grading on `NovikovSeries R H N × NovikovSeries R H N` concentrated in
cohomological degrees `1` (`LinearMap.range LinearMap.inl`) and `2`
(`LinearMap.range LinearMap.inr`). -/
noncomputable def twoDegreeGrading (R : Type uR) (H : Type uH) [CommRing R] [AddCommMonoid H]
    (N : H →+ ℝ) :
    InternalGrading (NovikovSeries R H N) (NovikovSeries R H N × NovikovSeries R H N) ℤ where
  piece j :=
    if j = 1 then
      LinearMap.range
        (LinearMap.inl (NovikovSeries R H N) (NovikovSeries R H N) (NovikovSeries R H N))
    else if j = 2 then
      LinearMap.range
        (LinearMap.inr (NovikovSeries R H N) (NovikovSeries R H N) (NovikovSeries R H N))
    else ⊥
  isInternal := by
    classical
    let P : ℤ → Submodule (NovikovSeries R H N) (NovikovSeries R H N × NovikovSeries R H N) :=
      fun j ↦
        if j = 1 then
          LinearMap.range
            (LinearMap.inl (NovikovSeries R H N) (NovikovSeries R H N) (NovikovSeries R H N))
        else if j = 2 then
          LinearMap.range
            (LinearMap.inr (NovikovSeries R H N) (NovikovSeries R H N) (NovikovSeries R H N))
        else ⊥
    have hPbot : ∀ {j : ℤ}, j ≠ 1 → j ≠ 2 → P j = ⊥ := fun {j} h1 h2 ↦ by
      dsimp only [P]
      simp only [h1, h2, ↓reduceIte]
    constructor
    · intro f g hfg
      have hzero : DirectSum.coeAddMonoidHom P (f - g) = 0 := by rw [map_sub, hfg, sub_self]
      have hother : ∀ j : ℤ, j ≠ 1 → j ≠ 2 → (f - g) j = 0 := fun j h1 h2 ↦ Subtype.ext <| by
        have hmem : ((f - g) j : NovikovSeries R H N × NovikovSeries R H N) ∈ P j :=
          ((f - g) j).property
        rwa [hPbot h1 h2] at hmem
      have hsupp : (f - g).support ⊆ ({1, 2} : Finset ℤ) := fun j hj ↦ by
        rw [DFinsupp.mem_support_iff] at hj
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hj (hother j hnot.1 hnot.2)
      have hsum : (((f - g) 1 : NovikovSeries R H N × NovikovSeries R H N) +
          ((f - g) 2 : NovikovSeries R H N × NovikovSeries R H N)) = 0 := by
        rw [← hzero, DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
          DFinsupp.sum_of_support_subset hsupp (fun _ _ ↦ rfl)]
        simp only [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
          Finset.sum_singleton]
      obtain ⟨x, hx⟩ := ((f - g) 1).property
      obtain ⟨y, hy⟩ := ((f - g) 2).property
      have hxy : (x, y) = (0 : NovikovSeries R H N × NovikovSeries R H N) := by
        have h1' : ((f - g) 1 : NovikovSeries R H N × NovikovSeries R H N) = (x, 0) := hx.symm
        have h2' : ((f - g) 2 : NovikovSeries R H N × NovikovSeries R H N) = (0, y) := hy.symm
        rw [h1', h2'] at hsum
        simpa only [Prod.mk_add_mk, add_zero, zero_add] using hsum
      have hx0 : x = 0 := congrArg Prod.fst hxy
      have hy0 : y = 0 := congrArg Prod.snd hxy
      have hfg0 : f - g = 0 := by
        apply DFinsupp.ext
        intro j
        by_cases h1 : j = 1
        · subst h1; exact Subtype.ext (by rw [← hx, hx0, map_zero]; rfl)
        · by_cases h2 : j = 2
          · subst h2; exact Subtype.ext (by rw [← hy, hy0, map_zero]; rfl)
          · exact hother j h1 h2
      exact sub_eq_zero.mp hfg0
    · intro p
      refine ⟨DirectSum.of (fun j ↦ P j) 1 ⟨(p.1, 0), ⟨p.1, rfl⟩⟩ +
        DirectSum.of (fun j ↦ P j) 2 ⟨(0, p.2), ⟨p.2, rfl⟩⟩, ?_⟩
      rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      exact Prod.ext (add_zero p.1) (zero_add p.2)

/-- Degree-`1` piece of `twoDegreeGrading` as the range of `LinearMap.inl`. -/
theorem twoDegreeGrading_piece_one {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H]
    {N : H →+ ℝ} :
    (twoDegreeGrading R H N).piece 1 =
      LinearMap.range
        (LinearMap.inl (NovikovSeries R H N) (NovikovSeries R H N) (NovikovSeries R H N)) :=
  rfl

/-- Degree-`2` piece of `twoDegreeGrading` as the range of `LinearMap.inr`. -/
theorem twoDegreeGrading_piece_two {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H]
    {N : H →+ ℝ} :
    (twoDegreeGrading R H N).piece 2 =
      LinearMap.range
        (LinearMap.inr (NovikovSeries R H N) (NovikovSeries R H N) (NovikovSeries R H N)) :=
  rfl

/-- Every homogeneous piece of `twoDegreeGrading` outside degrees `1` and `2` is `⊥`. -/
@[simp]
theorem twoDegreeGrading_piece_of_ne {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H]
    {N : H →+ ℝ} {j : ℤ} (h1 : j ≠ 1) (h2 : j ≠ 2) :
    (twoDegreeGrading R H N).piece j = ⊥ := by
  change (if j = 1 then _ else if j = 2 then _ else ⊥) = ⊥
  simp only [h1, h2, ↓reduceIte]

/-- An element of `Λ × Λ` has degree `1` in `twoDegreeGrading` iff its second coordinate
vanishes. -/
@[simp, grind =]
theorem mem_twoDegreeGrading_piece_one_iff {R : Type uR} {H : Type uH} [CommRing R]
    [AddCommMonoid H] {N : H →+ ℝ} {x : NovikovSeries R H N × NovikovSeries R H N} :
    x ∈ (twoDegreeGrading R H N).piece 1 ↔ x.2 = 0 :=
  ⟨fun ⟨_, ha⟩ ↦ (Prod.mk.inj ha).2.symm, fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩

/-- An element of `Λ × Λ` has degree `2` in `twoDegreeGrading` iff its first coordinate
vanishes. -/
@[simp, grind =]
theorem mem_twoDegreeGrading_piece_two_iff {R : Type uR} {H : Type uH} [CommRing R]
    [AddCommMonoid H] {N : H →+ ℝ} {x : NovikovSeries R H N × NovikovSeries R H N} :
    x ∈ (twoDegreeGrading R H N).piece 2 ↔ x.1 = 0 :=
  ⟨fun ⟨_, hb⟩ ↦ (Prod.mk.inj hb).1.symm, fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩

/-- The degree-`1` piece of `twoDegreeGrading` is closed in the product period topology. -/
theorem isClosed_twoDegreeGrading_piece_one {R : Type uR} {H : Type uH} [CommRing R]
    [AddCommMonoid H] {N : H →+ ℝ} :
    IsClosed ((twoDegreeGrading R H N).piece 1 :
      Set (NovikovSeries R H N × NovikovSeries R H N)) := by
  have hset : ((twoDegreeGrading R H N).piece 1 :
      Set (NovikovSeries R H N × NovikovSeries R H N)) =
      Prod.snd ⁻¹' {(0 : NovikovSeries R H N)} := by
    ext x
    simp only [SetLike.mem_coe, mem_twoDegreeGrading_piece_one_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact isClosed_singleton.preimage continuous_snd

/-- The degree-`2` piece of `twoDegreeGrading` is closed in the product period topology. -/
theorem isClosed_twoDegreeGrading_piece_two {R : Type uR} {H : Type uH} [CommRing R]
    [AddCommMonoid H] {N : H →+ ℝ} :
    IsClosed ((twoDegreeGrading R H N).piece 2 :
      Set (NovikovSeries R H N × NovikovSeries R H N)) := by
  have hset : ((twoDegreeGrading R H N).piece 2 :
      Set (NovikovSeries R H N × NovikovSeries R H N)) =
      Prod.fst ⁻¹' {(0 : NovikovSeries R H N)} := by
    ext x
    simp only [SetLike.mem_coe, mem_twoDegreeGrading_piece_two_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hset]
  exact isClosed_singleton.preimage continuous_fst

/-- Product period filtration `U_C × U_C` on `NovikovSeries R H N × NovikovSeries R H N`. -/
noncomputable def twoDegreeFiltration (R : Type uR) (H : Type uH) [CommRing R] [AddCommMonoid H]
    (N : H →+ ℝ) (C : ℝ) : AddSubgroup (NovikovSeries R H N × NovikovSeries R H N) :=
  (NovikovSeries.periodFiltration R N C).prod (NovikovSeries.periodFiltration R N C)

/-- Definitional formula for `twoDegreeFiltration`. -/
theorem twoDegreeFiltration_def {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H]
    {N : H →+ ℝ} (C : ℝ) :
    twoDegreeFiltration R H N C =
      (NovikovSeries.periodFiltration R N C).prod (NovikovSeries.periodFiltration R N C) :=
  rfl

/-- Membership in `twoDegreeFiltration R H N C` holds iff both coordinates lie in
`NovikovSeries.periodFiltration R N C`. -/
@[simp, grind =]
theorem mem_twoDegreeFiltration_iff {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H]
    {N : H →+ ℝ} {C : ℝ} {x : NovikovSeries R H N × NovikovSeries R H N} :
    x ∈ twoDegreeFiltration R H N C ↔
      x.1 ∈ NovikovSeries.periodFiltration R N C ∧
        x.2 ∈ NovikovSeries.periodFiltration R N C :=
  Iff.rfl

/-- The product period-filtration subgroups `twoDegreeFiltration R H N C` form a neighborhood basis
of `0` in `NovikovSeries R H N × NovikovSeries R H N`. -/
theorem hasBasis_nhds_zero_twoDegreeFiltration {R : Type uR} {H : Type uH} [CommRing R]
    [AddCommMonoid H] {N : H →+ ℝ} :
    (𝓝 (0 : NovikovSeries R H N × NovikovSeries R H N)).HasBasis (fun _ : ℝ ↦ True)
      (fun C ↦ (twoDegreeFiltration R H N C :
        Set (NovikovSeries R H N × NovikovSeries R H N))) := by
  have hprod : (𝓝 ((0 : NovikovSeries R H N), (0 : NovikovSeries R H N))).HasBasis
      (fun _ : ℝ × ℝ ↦ True)
      (fun p ↦ (NovikovSeries.periodFiltration R N p.1 : Set (NovikovSeries R H N)) ×ˢ
        (NovikovSeries.periodFiltration R N p.2 : Set (NovikovSeries R H N))) := by
    rw [nhds_prod_eq]
    simpa only [and_self] using
      NovikovSeries.hasBasis_nhds_zero.prod NovikovSeries.hasBasis_nhds_zero
  refine hprod.to_hasBasis ?_ ?_
  · rintro ⟨C₁, C₂⟩ _
    refine ⟨max C₁ C₂, trivial, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨NovikovSeries.antitone_periodFiltration (le_max_left C₁ C₂) ha,
      NovikovSeries.antitone_periodFiltration (le_max_right C₁ C₂) hb⟩
  · intro C _
    exact ⟨(C, C), trivial, subset_rfl⟩

/-- Two-degree curved filtered `A∞`-algebra on `NovikovSeries R H N × NovikovSeries R H N`
concentrated in degrees `1` and `2`, with curvature `m 0 _ = (0, y₀)`, unary operation
`m 1 x = (0, c * (x 0).1)` for `c ∈ periodFiltration R N 0`, and `m (k + 2) = 0`. -/
noncomputable def twoDegreeCurvedAlgebra {R : Type uR} {H : Type uH} [CommRing R]
    [AddCommMonoid H] {N : H →+ ℝ} (y₀ c : NovikovSeries R H N)
    (hc : c ∈ NovikovSeries.periodFiltration R N 0) :
    CurvedFilteredAInfinityAlgebra R H N (NovikovSeries R H N × NovikovSeries R H N) where
  grading := twoDegreeGrading R H N
  filtration := twoDegreeFiltration R H N
  filtration_antitone _ _ hCD _ hp :=
    ⟨NovikovSeries.antitone_periodFiltration hCD hp.1,
      NovikovSeries.antitone_periodFiltration hCD hp.2⟩
  filtration_smul hc' hx :=
    ⟨NovikovSeries.mul_mem_periodFiltration hc' hx.1,
      NovikovSeries.mul_mem_periodFiltration hc' hx.2⟩
  filtration_isClosed C :=
    (NovikovSeries.isClosed_periodFiltration C).prod (NovikovSeries.isClosed_periodFiltration C)
  filtration_separated _ hx :=
    Prod.ext (NovikovSeries.eq_zero_of_forall_mem_periodFiltration fun C ↦ (hx C).1)
      (NovikovSeries.eq_zero_of_forall_mem_periodFiltration fun C ↦ (hx C).2)
  m
    | 0 =>
      { toFun := fun _ ↦ (0, y₀)
        map_update_add' := fun _ i ↦ i.elim0
        map_update_smul' := fun _ i ↦ i.elim0 }
    | 1 =>
      { toFun := fun x ↦ (0, c * (x 0).1)
        map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp [mul_add]
        map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp [mul_left_comm] }
    | _ + 2 => 0
  m_degree k := by
    match k with
    | 0 =>
      refine MultilinearMap.isHomogeneous_def.2 fun d x _ ↦ ?_
      change (0, y₀) ∈ (twoDegreeGrading R H N).piece ((∑ i : Fin 0, d i) + (2 - ((0 : ℕ) : ℤ)))
      have hdeg : (∑ i : Fin 0, d i) + (2 - ((0 : ℕ) : ℤ)) = 2 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, sub_zero, zero_add]
      rw [hdeg]
      exact mem_twoDegreeGrading_piece_two_iff.2 rfl
    | 1 =>
      refine MultilinearMap.isHomogeneous_def.2 fun d x hx ↦ ?_
      have h0 : x 0 ∈ (twoDegreeGrading R H N).piece (d 0) := hx 0
      change (0, c * (x 0).1) ∈
        (twoDegreeGrading R H N).piece ((∑ i : Fin 1, d i) + (2 - ((1 : ℕ) : ℤ)))
      by_cases hd : d 0 = 1
      · have hdeg : (∑ i : Fin 1, d i) + (2 - ((1 : ℕ) : ℤ)) = 2 := by
          simp only [Fin.sum_univ_one, hd, Nat.cast_one]
          omega
        rw [hdeg]
        exact mem_twoDegreeGrading_piece_two_iff.2 rfl
      · have hx1 : (x 0).1 = 0 := by
          by_cases hd2 : d 0 = 2
          · rw [hd2, mem_twoDegreeGrading_piece_two_iff] at h0; exact h0
          · rw [twoDegreeGrading_piece_of_ne hd hd2] at h0
            exact congrArg Prod.fst h0
        rw [hx1, mul_zero]
        exact zero_mem _
    | _ + 2 => exact MultilinearMap.isHomogeneous_zero _ _ _
  m_filtration k hk r x hx := by
    match k with
    | 0 => exact (lt_irrefl 0 hk).elim
    | 1 =>
      rw [Fin.sum_univ_one, mem_twoDegreeFiltration_iff]
      refine ⟨zero_mem _, ?_⟩
      change c * (x 0).1 ∈ NovikovSeries.periodFiltration R N (r 0)
      simpa only [zero_add] using NovikovSeries.mul_mem_periodFiltration hc (hx 0).1
    | _ + 2 => exact zero_mem _
  m_aInfinity n d x _ := by
    let ops : ∀ k : ℕ, MultilinearMap (RingHom.id (NovikovSeries R H N))
        (fun _ : Fin k ↦ NovikovSeries R H N × NovikovSeries R H N)
        (NovikovSeries R H N × NovikovSeries R H N)
      | 0 =>
        { toFun := fun _ ↦ (0, y₀)
          map_update_add' := fun _ i ↦ i.elim0
          map_update_smul' := fun _ i ↦ i.elim0 }
      | 1 =>
        { toFun := fun z ↦ (0, c * (z 0).1)
          map_update_add' := fun _ i _ _ ↦ by fin_cases i; simp [mul_add]
          map_update_smul' := fun _ i _ _ ↦ by fin_cases i; simp [mul_left_comm] }
      | _ + 2 => 0
    have hops_fst : ∀ (s : ℕ) (v : Fin s → NovikovSeries R H N × NovikovSeries R H N),
        (ops s v).1 = 0 := fun s _ ↦ by
      match s with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
    have hops_ge_two : ∀ {k : ℕ}, 2 ≤ k → ops k = 0 := fun {k} hk ↦ by
      match k with
      | 0 => omega
      | 1 => omega
      | _ + 2 => rfl
    have hterm : ∀ r s t : ℕ, stasheffTerm ops d x r s t = 0 := fun r s t ↦ by
      by_cases h : r + s + t = n
      · rw [stasheffTerm_of_eq _ _ _ h]
        by_cases hrt : r = 0 ∧ t = 0
        · rcases hrt with ⟨rfl, rfl⟩
          rw [fin_append_zero_one_zero]
          have hinner : ops 1 (fun _ : Fin 1 ↦ ops s fun j : Fin s ↦ x ⟨0 + j.1, by omega⟩) = 0 :=
            Prod.ext rfl (by change c * (ops s _).1 = 0; rw [hops_fst, mul_zero])
          rw [hinner, smul_zero]
        · rw [hops_ge_two (by omega), zero_apply, smul_zero]
      · exact stasheffTerm_of_ne _ _ _ h
    change ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
      stasheffTerm ops d x r s t = 0
    simp only [hterm, Finset.sum_const_zero]

section TwoDegreeCurvedAlgebraSimp

variable {R : Type uR} {H : Type uH} [CommRing R] [AddCommMonoid H] {N : H →+ ℝ}
  (y₀ c : NovikovSeries R H N) (hc : c ∈ NovikovSeries.periodFiltration R N 0)

@[simp]
theorem twoDegreeCurvedAlgebra_grading :
    (twoDegreeCurvedAlgebra y₀ c hc).grading = twoDegreeGrading R H N := rfl

@[simp]
theorem twoDegreeCurvedAlgebra_filtration :
    (twoDegreeCurvedAlgebra y₀ c hc).filtration = twoDegreeFiltration R H N := rfl

@[simp]
theorem twoDegreeCurvedAlgebra_m_zero
    (x : Fin 0 → NovikovSeries R H N × NovikovSeries R H N) :
    (twoDegreeCurvedAlgebra y₀ c hc).m 0 x = (0, y₀) := rfl

@[simp]
theorem twoDegreeCurvedAlgebra_m_one
    (x : Fin 1 → NovikovSeries R H N × NovikovSeries R H N) :
    (twoDegreeCurvedAlgebra y₀ c hc).m 1 x = (0, c * (x 0).1) := rfl

@[simp]
theorem twoDegreeCurvedAlgebra_m_add_two (k : ℕ) :
    (twoDegreeCurvedAlgebra y₀ c hc).m (k + 2) = 0 := rfl

/-- Evaluation of `mcTerm 0` on `twoDegreeCurvedAlgebra`. -/
theorem twoDegreeCurvedAlgebra_mcTerm_zero
    (x : NovikovSeries R H N × NovikovSeries R H N) :
    (twoDegreeCurvedAlgebra y₀ c hc).mcTerm 0 x = (0, y₀) := rfl

@[simp]
theorem twoDegreeCurvedAlgebra_mcTerm_one
    (x : NovikovSeries R H N × NovikovSeries R H N) :
    (twoDegreeCurvedAlgebra y₀ c hc).mcTerm 1 x = (0, c * x.1) := rfl

@[simp]
theorem twoDegreeCurvedAlgebra_mcTerm_add_two (k : ℕ)
    (x : NovikovSeries R H N × NovikovSeries R H N) :
    (twoDegreeCurvedAlgebra y₀ c hc).mcTerm (k + 2) x = 0 := rfl

/-- For every `x : Λ × Λ`, the Maurer--Cartan series of `twoDegreeCurvedAlgebra y₀ c hc` at `x`
converges to `(0, y₀ + c * x.1)`. -/
theorem hasMaurerCartanSum_twoDegreeCurvedAlgebra
    (x : NovikovSeries R H N × NovikovSeries R H N) :
    (twoDegreeCurvedAlgebra y₀ c hc).HasMaurerCartanSum x (0, y₀ + c * x.1) := by
  rw [CurvedFilteredAInfinityAlgebra.hasMaurerCartanSum_iff]
  have hzero : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) →
      (twoDegreeCurvedAlgebra y₀ c hc).mcTerm k x = 0 := by
    intro k hk
    match k with
    | 0 => exact (hk (by simp)).elim
    | 1 => exact (hk (by simp)).elim
    | _ + 2 => rfl
  have hfin : ∑ k ∈ ({0, 1} : Finset ℕ), (twoDegreeCurvedAlgebra y₀ c hc).mcTerm k x =
      (0, y₀ + c * x.1) := by
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      twoDegreeCurvedAlgebra_mcTerm_zero, twoDegreeCurvedAlgebra_mcTerm_one]
    exact Prod.ext (add_zero 0) rfl
  rw [← hfin]
  exact hasSum_sum_of_ne_finset_zero hzero

end TwoDegreeCurvedAlgebraSimp

end TwoDegreeCurvedAlgebra

namespace CurvedFilteredAInfinityAlgebra

section Witnesses

/-- **Unobstructed uncurved witness**: there exists a nontrivial curved filtered `A∞`-algebra over
`NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)` with vanishing curvature that is unobstructed. -/
theorem exists_nontrivial_unobstructed :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) A)
      (_ : TopologicalSpace A) (_ : Nontrivial A)
      (𝒜 : CurvedFilteredAInfinityAlgebra ℚ ℝ (AddMonoidHom.id ℝ) A),
      𝒜.m 0 Fin.elim0 = 0 ∧ 𝒜.IsUnobstructed := by
  let 𝒜 := twoDegreeCurvedAlgebra (R := ℚ) (H := ℝ) (N := AddMonoidHom.id ℝ) 0 0 (zero_mem _)
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, 𝒜, rfl,
    𝒜.isUnobstructed_of_m_zero_eq_zero rfl⟩

/-- **Obstructed curved witness**: there exists a nontrivial curved filtered `A∞`-algebra over
`NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)` with nonzero curvature `m 0` and nonzero differential `m 1`
that is obstructed, proved via `isObstructed_of_filtration_shift`. -/
theorem exists_nontrivial_obstructed :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) A)
      (_ : TopologicalSpace A) (_ : Nontrivial A)
      (𝒜 : CurvedFilteredAInfinityAlgebra ℚ ℝ (AddMonoidHom.id ℝ) A),
      𝒜.m 0 Fin.elim0 ≠ 0 ∧ 𝒜.m 1 ≠ 0 ∧ 𝒜.IsObstructed := by
  let c1 : NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ) := NovikovSeries.single (1 : ℝ) (1 : ℚ)
  have hc1_1 : c1 ∈ NovikovSeries.periodFiltration ℚ (AddMonoidHom.id ℝ) 1 :=
    NovikovSeries.single_mem_periodFiltration (1 : ℝ) (1 : ℚ)
  have hc1_0 : c1 ∈ NovikovSeries.periodFiltration ℚ (AddMonoidHom.id ℝ) 0 :=
    NovikovSeries.antitone_periodFiltration (by norm_num) hc1_1
  let 𝒜 := twoDegreeCurvedAlgebra c1 c1 hc1_0
  have hm0_ne : 𝒜.m 0 Fin.elim0 ≠ 0 := fun h0 ↦
    one_ne_zero (NovikovSeries.single_eq_zero_iff.mp (congrArg Prod.snd h0))
  have hm1_ne : 𝒜.m 1 ≠ 0 := fun h1 ↦ by
    have happ := congrArg
      (fun f ↦ (f (fun _ ↦ ((1 : NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)), 0))).2) h1
    change c1 * 1 = 0 at happ
    rw [mul_one] at happ
    exact one_ne_zero (NovikovSeries.single_eq_zero_iff.mp happ)
  have hobs : 𝒜.IsObstructed := by
    refine isObstructed_of_filtration_shift
      (LinearMap.snd (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ))
        (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)))
      continuous_snd (h := (1 : ℝ)) (r := (1 : ℚ)) one_ne_zero (C_err := (2 : ℝ))
      (by simp) (err := 0) (zero_mem _) (by change c1 = c1 + 0; rw [add_zero]) ?_
    intro δ _ b _ hbδ k hk
    match k with
    | 0 => exact (Nat.not_succ_le_zero 0 hk).elim
    | 1 =>
      exact NovikovSeries.antitone_periodFiltration (min_le_right _ _)
        (NovikovSeries.mul_mem_periodFiltration hc1_1 hbδ.1)
    | _ + 2 =>
      change (0 : NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) ∈ _
      exact zero_mem _
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, 𝒜, hm0_ne, hm1_ne, hobs⟩

/-- **Curved yet unobstructed witness (hypothesis sharpness)**: there exists a nontrivial curved
filtered `A∞`-algebra over `NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)` with nonzero curvature
`m 0 ≠ 0` that is nevertheless unobstructed, because `m 1` preserves filtration without raising
valuation and cancels `m 0` on a positive-valuation degree-`1` element. -/
theorem exists_nontrivial_curved_unobstructed :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module (NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) A)
      (_ : TopologicalSpace A) (_ : Nontrivial A)
      (𝒜 : CurvedFilteredAInfinityAlgebra ℚ ℝ (AddMonoidHom.id ℝ) A),
      𝒜.m 0 Fin.elim0 ≠ 0 ∧ 𝒜.IsUnobstructed := by
  let c2 : NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ) := NovikovSeries.single (2 : ℝ) (1 : ℚ)
  have h1_0 : (1 : NovikovSeries ℚ ℝ (AddMonoidHom.id ℝ)) ∈
      NovikovSeries.periodFiltration ℚ (AddMonoidHom.id ℝ) 0 :=
    NovikovSeries.one_mem_periodFiltration_zero
  let 𝒜 := twoDegreeCurvedAlgebra (-c2) 1 h1_0
  have hm0_ne : 𝒜.m 0 Fin.elim0 ≠ 0 := fun h0 ↦
    one_ne_zero (NovikovSeries.single_eq_zero_iff.mp (neg_eq_zero.mp (congrArg Prod.snd h0)))
  have hb_sum : 𝒜.HasMaurerCartanSum (c2, 0) 0 := by
    simpa only [one_mul, neg_add_cancel, Prod.mk_zero_zero] using
      hasMaurerCartanSum_twoDegreeCurvedAlgebra (-c2) 1 h1_0 (c2, 0)
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, 𝒜, hm0_ne,
    ⟨(c2, 0), mem_twoDegreeGrading_piece_one_iff.2 rfl, ⟨2, by norm_num,
      NovikovSeries.single_mem_periodFiltration (2 : ℝ) (1 : ℚ), zero_mem _⟩, hb_sum⟩⟩

end Witnesses

end CurvedFilteredAInfinityAlgebra

end TauCeti
