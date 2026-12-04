module

public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Filtered Cochain Complexes, Spectral Page Bounds, and Artin–Rees Stabilization

For an `ℕ`-indexed cochain complex `(C, d)` of left `A`-modules equipped with filtrations
`Ψ j : ℕ → Submodule R (C j)` compatible with a ring filtration `F : ℕ → Submodule R A`, this
module constructs the induced cohomology filtration `cochainHFiltration`, the graded differentials
`gradedDiff` and graded cohomology `gradedCochainH`, and the finite-step spectral page pieces
`cochainSpectralPage`. Over a ring with Noetherian associated graded `AssociatedGraded F` and good
filtrations `Ψ j`, Artin–Rees bounded equivalence yields finite-step stabilization
`E_r^{j,p} ≃ gr_p H^j` and a graded-to-filtered vanishing criterion; over a field, cumulative
graded dimension bounds transfer to `cochainHFiltration`. All results are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.Algebra.Filtration.cochainCoboundary`, `PaperLib.Algebra.Filtration.cochainH`, and
  `PaperLib.Algebra.Filtration.cochainHFiltration`: cochain coboundaries, cohomology modules,
  and the induced filtration on cohomology.
* `PaperLib.Algebra.Filtration.gradedDiff`, `PaperLib.Algebra.Filtration.gradedCoboundary`, and
  `PaperLib.Algebra.Filtration.gradedCochainH`: induced differentials and cohomology on graded
  pieces.
* `PaperLib.Algebra.Filtration.cochainApproxCycle`,
  `PaperLib.Algebra.Filtration.cochainApproxBoundary`, and
  `PaperLib.Algebra.Filtration.cochainSpectralPage`: `r`-step approximate cocycles, approximate
  coboundaries, and spectral page pieces `E_r^{j,p}`.

## Main results

* `PaperLib.Algebra.Filtration.cochainSpectralPageOneEquiv`: canonical `R`-linear isomorphism
  `E_1^{j,p} ≃ₗ[R] gradedCochainH Ψ d hd_filt j p`.
* `PaperLib.Algebra.Filtration.cochainSpectralPageEquivOfShift` and
  `PaperLib.Algebra.Filtration.cochainSpectralPage_equiv_gradedCohomology_of_artinRees`:
  Artin–Rees stabilization of `GradedModulePiece (cochainHFiltration Ψ d j) p` to `E_r`.
* `PaperLib.Algebra.Filtration.subsingleton_cochainH_of_gradedCochainH_subsingleton`: vanishing of
  filtered cohomology from vanishing of graded cohomology.
* `PaperLib.Algebra.Filtration.finrank_cochainSpectralPage_antitone`,
  `PaperLib.Algebra.Filtration.finrank_cochainSpectralPage_le_gradedCochainH`,
  `PaperLib.Algebra.Filtration.finrank_gradedPiece_cochainHFiltration_le`,
  `PaperLib.Algebra.Filtration.finrank_cochainHFiltration_le_sum`, and
  `PaperLib.Algebra.Filtration.finrank_cochainHFiltration_le_of_bound`: field-dimension
  antitonicity and cumulative growth bounds on `cochainHFiltration`.
* `PaperLib.Algebra.Filtration.isNoetherianRing_associatedGraded_trivialFiltration` and
  `PaperLib.Algebra.Filtration.exists_nontrivial_cochainSpectralPage_degeneration`: Noetherianity
  of the trivial associated graded ring and a strict `E_1 → E_2` degeneration witness.

## References

* J.-E. Björk, *Rings of Differential Operators*, North-Holland (1979), Ch. 2.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Univ. Press (2001).
-/

public section

namespace PaperLib.Algebra.Filtration

open _root_.Algebra.Filtration

section CochainComplex
variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R (C j)] [∀ j, Module A (C j)]
  [∀ j, IsScalarTower R A (C j)]

/-! ### Cochain cohomology and induced cohomology filtration -/
section CochainCohomology
variable {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)]

/-- Coboundary `A`-submodule `cochainCoboundary d j ≤ C j` (`⊥` at `0`, `range (d j')` else). -/
@[expose] def cochainCoboundary (d : ∀ j, C j →ₗ[A] C (j + 1)) : ∀ j : ℕ, Submodule A (C j)
  | 0 => ⊥ | j' + 1 => LinearMap.range (d j')

/-- At degree `0`, `cochainCoboundary d 0 = ⊥`. -/
@[simp, grind =] theorem cochainCoboundary_zero (d : ∀ j, C j →ₗ[A] C (j + 1)) :
    cochainCoboundary d 0 = ⊥ := rfl

/-- At degree `j + 1`, `cochainCoboundary d (j + 1) = LinearMap.range (d j)`. -/
@[simp, grind =] theorem cochainCoboundary_succ (d : ∀ j, C j →ₗ[A] C (j + 1)) (j : ℕ) :
    cochainCoboundary d (j + 1) = LinearMap.range (d j) := rfl

/-- When `d (j + 1) (d j x) = 0`, every coboundary lies in `LinearMap.ker (d j)`. -/
theorem cochainCoboundary_le_ker {d : ∀ j, C j →ₗ[A] C (j + 1)}
    (hd_comp : ∀ j x, d (j + 1) (d j x) = 0) (j : ℕ) :
    cochainCoboundary d j ≤ LinearMap.ker (d j) := by
  cases j with | zero => simp | succ j' => rintro _ ⟨x, rfl⟩; exact hd_comp j' x

/-- Degree-`j` cohomology `A`-module `ker (d j) ⧸ coboundaries` of `(C, d)`. -/
abbrev cochainH (d : ∀ j, C j →ₗ[A] C (j + 1)) (j : ℕ) : Type _ :=
  LinearMap.ker (d j) ⧸ (cochainCoboundary d j).comap (LinearMap.ker (d j)).subtype

/-- `cochainH d j` is subsingleton iff `LinearMap.ker (d j) ≤ cochainCoboundary d j`. -/
theorem subsingleton_cochainH_iff (d : ∀ j, C j →ₗ[A] C (j + 1)) (j : ℕ) :
    Subsingleton (cochainH d j) ↔ LinearMap.ker (d j) ≤ cochainCoboundary d j := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  exact ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.2⟩

/-- Induced cohomology filtration `cochainHFiltration Ψ d j` on `cochainH d j`. -/
@[expose] def cochainHFiltration (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (j : ℕ) : ℕ → Submodule R (cochainH d j) :=
  quotientFiltration (subspaceFiltration (Ψ j) (LinearMap.ker (d j)))
    ((cochainCoboundary d j).comap (LinearMap.ker (d j)).subtype)

/-- Membership characterization of `cochainHFiltration Ψ d j p`. -/
@[grind =] theorem mem_cochainHFiltration_iff (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (j p : ℕ) (ξ : cochainH d j) :
    ξ ∈ cochainHFiltration Ψ d j p ↔ ∃ x : LinearMap.ker (d j), (x : C j) ∈ Ψ j p ∧
      ((cochainCoboundary d j).comap (LinearMap.ker (d j)).subtype).mkQ x = ξ := by
  simp only [cochainHFiltration, mem_pushforwardModuleFiltration_iff,
    mem_pullbackModuleFiltration_iff]; rfl

/-- `SetLike.GradedSMul` instance on `cochainHFiltration Ψ d j`. -/
instance instGradedSMulCochainHFiltration (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (j : ℕ) [SetLike.GradedSMul F (Ψ j)] :
    SetLike.GradedSMul F (cochainHFiltration Ψ d j) :=
  instGradedSMulPushforwardModuleFiltration F (subspaceFiltration (Ψ j) (LinearMap.ker (d j))) _

/-- `IsModuleFiltration` instance on `cochainHFiltration Ψ d j`. -/
instance instIsModuleFiltrationCochainHFiltration (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (j : ℕ)
    [IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))] :
    IsModuleFiltration F (prev F) (cochainHFiltration Ψ d j)
      (modulePrev (cochainHFiltration Ψ d j)) :=
  instIsModuleFiltrationPushforwardModuleFiltration F _ _

/-- `IsExhaustiveModule` instance on `cochainHFiltration Ψ d j` when `Ψ j` is exhaustive. -/
instance instIsExhaustiveModuleCochainHFiltration (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (j : ℕ) [IsFiltration (Ψ j) (modulePrev (Ψ j))]
    [IsExhaustiveModule (Ψ j)] : IsExhaustiveModule (cochainHFiltration Ψ d j) :=
  (isExhaustiveModule_iff_forall_exists_mem fun _ _ hmn _ hξ ↦ by
    obtain ⟨x, hx, rfl⟩ := (mem_cochainHFiltration_iff Ψ d j _ _).mp hξ
    exact (mem_cochainHFiltration_iff Ψ d j _ _).mpr ⟨x, moduleMono (Ψ j) hmn hx, rfl⟩).mpr
    fun ξ ↦ let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ξ
      let ⟨k, hk⟩ := exists_mem_module (Ψ j) x.1
      ⟨k, hx ▸ (mem_cochainHFiltration_iff Ψ d j k _).mpr ⟨x, hk, rfl⟩⟩
end CochainCohomology

/-! ### Graded cochain differentials and graded cohomology -/

/-- Induced `R`-linear differential on degree-`p` graded module pieces. -/
@[expose] def gradedDiff (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j)) (j p : ℕ) :
    GradedModulePiece (Ψ j) p →ₗ[R] GradedModulePiece (Ψ (j + 1)) p :=
  mapGradedModulePiece (hd_filt j) p

/-- Action of `gradedDiff Ψ d hd_filt j p` on principal symbols. -/
@[simp, grind =] theorem gradedDiff_principalSymbol (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (j p : ℕ) (x : Ψ j p) : gradedDiff Ψ d hd_filt j p (modulePrincipalSymbol (Ψ j) p x) =
      modulePrincipalSymbol (Ψ (j + 1)) p
        ⟨d j x.1, (isFilteredLinearMap_iff (Ψ j) (Ψ (j + 1)) (d j)).mp (hd_filt j) p x.2⟩ :=
  mapGradedModulePiece_principalSymbol (hd_filt j) p x

/-- Consecutive graded differentials compose to zero when `d (j + 1) (d j x) = 0`. -/
theorem gradedDiff_comp (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (hd_comp : ∀ j x, d (j + 1) (d j x) = 0) (j p : ℕ) (x : GradedModulePiece (Ψ j) p) :
    gradedDiff Ψ d hd_filt (j + 1) p (gradedDiff Ψ d hd_filt j p x) = 0 := by
  obtain ⟨m, rfl⟩ := modulePrincipalSymbol_surjective (Ψ j) p x
  rw [gradedDiff_principalSymbol, gradedDiff_principalSymbol, modulePrincipalSymbol_eq_zero_iff]
  change d (j + 1) (d j m.1) ∈ modulePrev (Ψ (j + 2)) p; rw [hd_comp j m.1]; exact zero_mem _

/-- Degree-`p` graded coboundary `R`-submodule at cochain index `j`. -/
@[expose] def gradedCoboundary (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j)) :
    ∀ j p : ℕ, Submodule R (GradedModulePiece (Ψ j) p)
  | 0, _ => ⊥ | j' + 1, p => LinearMap.range (gradedDiff Ψ d hd_filt j' p)

/-- At cochain degree `0`, `gradedCoboundary` is `⊥`. -/
@[simp, grind =] theorem gradedCoboundary_zero (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (p : ℕ) : gradedCoboundary Ψ d hd_filt 0 p = ⊥ := rfl

/-- At cochain degree `j + 1`, `gradedCoboundary` is `LinearMap.range (gradedDiff ... j p)`. -/
@[simp, grind =] theorem gradedCoboundary_succ (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (j p : ℕ) : gradedCoboundary Ψ d hd_filt (j + 1) p =
      LinearMap.range (gradedDiff Ψ d hd_filt j p) := rfl

/-- Graded coboundaries lie in the kernel of `gradedDiff`. -/
theorem gradedCoboundary_le_ker (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (hd_comp : ∀ j x, d (j + 1) (d j x) = 0) (j p : ℕ) :
    gradedCoboundary Ψ d hd_filt j p ≤ LinearMap.ker (gradedDiff Ψ d hd_filt j p) := by
  cases j with | zero => simp | succ => rintro _ ⟨_, rfl⟩; exact gradedDiff_comp _ _ _ hd_comp _ _ _

/-- Degree-`(j, p)` graded cohomology `R`-module of `(C, d, Ψ)`. -/
abbrev gradedCochainH (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j)) (j p : ℕ) : Type _ :=
  LinearMap.ker (gradedDiff Ψ d hd_filt j p) ⧸
    (gradedCoboundary Ψ d hd_filt j p).comap (LinearMap.ker (gradedDiff Ψ d hd_filt j p)).subtype

/-! ### Finite-step spectral pages -/

/-- `r`-step approximate cocycles `Z_r^{j,p} = Ψ_j(p) ∩ d_j⁻¹(Ψ_{j+1}(p - r))`. -/
@[expose] def cochainApproxCycle (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (r j p : ℕ) : Submodule R (C j) :=
  Ψ j p ⊓ (if r ≤ p then Ψ (j + 1) (p - r) else ⊥).comap ((d j).restrictScalars R)

/-- Membership characterization for `cochainApproxCycle Ψ d r j p`. -/
@[grind =] theorem mem_cochainApproxCycle_iff (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (r j p : ℕ) (x : C j) : x ∈ cochainApproxCycle Ψ d r j p ↔
      x ∈ Ψ j p ∧ ((r ≤ p ∧ d j x ∈ Ψ (j + 1) (p - r)) ∨ (¬ r ≤ p ∧ d j x = 0)) := by
  rw [cochainApproxCycle, Submodule.mem_inf, Submodule.mem_comap,
    LinearMap.restrictScalars_apply]; split_ifs with hrp <;> simp [hrp]

/-- At `r = 0`, filteredness of `d j` makes `cochainApproxCycle Ψ d 0 j p = Ψ j p`. -/
theorem cochainApproxCycle_zero_eq {Ψ : ∀ j, ℕ → Submodule R (C j)} {d : ∀ j, C j →ₗ[A] C (j + 1)}
    {j : ℕ} (hd_filt : IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j)) (p : ℕ) :
    cochainApproxCycle Ψ d 0 j p = Ψ j p := by
  ext x; simp only [mem_cochainApproxCycle_iff, Nat.zero_le, Nat.sub_zero, true_and,
    not_true_eq_false, false_and, or_false, and_iff_left_iff_imp]
  exact fun hx ↦ (isFilteredLinearMap_iff (Ψ j) (Ψ (j + 1)) (d j)).mp hd_filt p hx

/-- At `r = 1`, `cochainApproxCycle Ψ d 1 j p = Ψ j p ⊓ (modulePrev (Ψ (j + 1)) p).comap _`. -/
theorem cochainApproxCycle_one_eq (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (j p : ℕ) : cochainApproxCycle Ψ d 1 j p =
      Ψ j p ⊓ (modulePrev (Ψ (j + 1)) p).comap ((d j).restrictScalars R) := by
  cases p <;> simp [cochainApproxCycle, modulePrev_zero, modulePrev_succ]

/-- `cochainApproxCycle` is antitone in the spectral page index `r`. -/
theorem cochainApproxCycle_antitone {Ψ : ∀ j, ℕ → Submodule R (C j)} {j : ℕ}
    (hΨ : Monotone (Ψ (j + 1))) (d : ∀ j, C j →ₗ[A] C (j + 1)) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (p : ℕ) : cochainApproxCycle Ψ d r₂ j p ≤ cochainApproxCycle Ψ d r₁ j p := by
  intro x hx; rw [mem_cochainApproxCycle_iff] at hx ⊢; refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨hr₂, hdx⟩ | ⟨_, hdx0⟩
  · exact Or.inl ⟨le_trans hr hr₂, hΨ (Nat.sub_le_sub_left hr p) hdx⟩
  · by_cases hr₁ : r₁ ≤ p <;> [exact Or.inl ⟨hr₁, hdx0.symm ▸ zero_mem _⟩; exact Or.inr ⟨hr₁, hdx0⟩]

/-- `r`-step approximate coboundaries `B_r^{j,p} = Ψ_j(p - 1) + d_{j-1}(Z_{r-1}^{j-1, p+r-1})`. -/
@[expose] def cochainApproxBoundary (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (r j p : ℕ) : Submodule R (C j) :=
  modulePrev (Ψ j) p ⊔ match j with
    | 0 => ⊥
    | j' + 1 => (cochainApproxCycle Ψ d (r - 1) j' (p + r - 1)).map ((d j').restrictScalars R)

/-- At `j = 0`, `cochainApproxBoundary` reduces to `modulePrev (Ψ 0) p`. -/
@[simp, grind =] theorem cochainApproxBoundary_zero (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (r p : ℕ) :
    cochainApproxBoundary Ψ d r 0 p = modulePrev (Ψ 0) p := by simp [cochainApproxBoundary]

/-- At `j = j' + 1`, `cochainApproxBoundary` equals `modulePrev (Ψ (j' + 1)) p ⊔ image`. -/
@[simp, grind =] theorem cochainApproxBoundary_succ (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (r j' p : ℕ) : cochainApproxBoundary Ψ d r (j' + 1) p =
      modulePrev (Ψ (j' + 1)) p ⊔ (cochainApproxCycle Ψ d (r - 1) j' (p + r - 1)).map
        ((d j').restrictScalars R) := rfl

private lemma map_cochainApproxCycle_prev_eq (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) {r : ℕ} (hr : 1 ≤ r) (j' p : ℕ) :
    (cochainApproxCycle Ψ d (r - 1) j' (p + r - 1)).map ((d j').restrictScalars R) =
      (Ψ j' (p + r - 1)).map ((d j').restrictScalars R) ⊓ Ψ (j' + 1) p := by
  have hle : r - 1 ≤ p + r - 1 := by omega
  have hsub : p + r - 1 - (r - 1) = p := by omega
  ext x; simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, Submodule.mem_inf,
    mem_cochainApproxCycle_iff]
  exact ⟨fun ⟨y, ⟨hyΨ, hdy⟩, hyx⟩ ↦ ⟨⟨y, hyΨ, hyx⟩,
      hdy.elim (fun ⟨_, h⟩ ↦ hyx ▸ hsub ▸ h) (fun ⟨h, _⟩ ↦ absurd hle h)⟩,
    fun ⟨⟨y, hyΨ, hyx⟩, hdy⟩ ↦ ⟨y, ⟨hyΨ, Or.inl ⟨hle, hsub.symm ▸ hyx.symm ▸ hdy⟩⟩, hyx⟩⟩

/-- At `r = 1` and `j = j' + 1`, filteredness of `d j'` simplifies `cochainApproxBoundary`. -/
theorem cochainApproxBoundary_one_succ {Ψ : ∀ j, ℕ → Submodule R (C j)}
    {d : ∀ j, C j →ₗ[A] C (j + 1)} {j' : ℕ}
    (hd_filt : IsFilteredLinearMap (Ψ j') (Ψ (j' + 1)) (d j')) (p : ℕ) :
    cochainApproxBoundary Ψ d 1 (j' + 1) p =
      modulePrev (Ψ (j' + 1)) p ⊔ (Ψ j' p).map ((d j').restrictScalars R) := by
  rw [cochainApproxBoundary_succ, Nat.sub_self, Nat.add_sub_cancel,
    cochainApproxCycle_zero_eq hd_filt]

/-- For `1 ≤ r₁ ≤ r₂`, `cochainApproxBoundary` is monotone in `r`. -/
theorem cochainApproxBoundary_mono {Ψ : ∀ j, ℕ → Submodule R (C j)}
    (hΨ : ∀ j, Monotone (Ψ j)) (d : ∀ j, C j →ₗ[A] C (j + 1)) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁)
    (hrr : r₁ ≤ r₂) (j p : ℕ) :
    cochainApproxBoundary Ψ d r₁ j p ≤ cochainApproxBoundary Ψ d r₂ j p := by
  cases j with | zero => simp | succ j' =>
    rw [cochainApproxBoundary_succ, cochainApproxBoundary_succ, map_cochainApproxCycle_prev_eq Ψ d
      hr₁ j' p, map_cochainApproxCycle_prev_eq Ψ d (le_trans hr₁ hrr) j' p]
    exact sup_le_sup_left (inf_le_inf_right _ (Submodule.map_mono (hΨ j' (by omega)))) _

/-- `r`-th spectral page piece `E_r^{j,p} = Z_r^{j,p} ⧸ (Z_r^{j,p} ∩ B_r^{j,p})`. -/
abbrev cochainSpectralPage (Ψ : ∀ j, ℕ → Submodule R (C j)) (d : ∀ j, C j →ₗ[A] C (j + 1))
    (r j p : ℕ) : Type _ := cochainApproxCycle Ψ d r j p ⧸
      (cochainApproxBoundary Ψ d r j p).comap (cochainApproxCycle Ψ d r j p).subtype

/-! ### Page-one identification, Artin–Rees stabilization, and vanishing over a ring -/
section SpectralBoundsRing
variable {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)]

private lemma mem_gradedCoboundary_iff_mem_approxBoundary (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (j p : ℕ) (z : cochainApproxCycle Ψ d 1 j p) : modulePrincipalSymbol (Ψ j) p ⟨z.1, z.2.1⟩ ∈
      gradedCoboundary Ψ d hd_filt j p ↔ z.1 ∈ cochainApproxBoundary Ψ d 1 j p := by
  cases j with
  | zero => simp [modulePrincipalSymbol_eq_zero_iff]
  | succ j' =>
    rw [gradedCoboundary_succ, LinearMap.mem_range, cochainApproxBoundary_one_succ (hd_filt j') p]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := modulePrincipalSymbol_surjective (Ψ j') p w
      rw [gradedDiff_principalSymbol, ← sub_eq_zero, ← map_sub,
        modulePrincipalSymbol_eq_zero_iff] at hw
      exact (show z.1 = (z.1 - d j' y.1) + d j' y.1 by abel) ▸ Submodule.add_mem_sup
        (by simpa [sub_eq_neg_add] using neg_mem hw) ⟨y.1, y.2, rfl⟩
    · rcases Submodule.mem_sup.mp hz with ⟨m, hm, b, hb, hmb⟩
      rcases Submodule.mem_map.mp hb with ⟨y, hy, hyb⟩; change d j' y = b at hyb; subst hyb
      refine ⟨modulePrincipalSymbol (Ψ j') p ⟨y, hy⟩, ?_⟩
      rw [gradedDiff_principalSymbol, ← sub_eq_zero, ← map_sub, modulePrincipalSymbol_eq_zero_iff]
      change d j' y - z.1 ∈ modulePrev (Ψ (j' + 1)) p
      rw [show d j' y - z.1 = -m by rw [← hmb]; abel]; exact neg_mem hm

/-- **First-page identification**: `E_1^{j,p} ≃ₗ[R] gradedCochainH Ψ d hd_filt j p`. -/
noncomputable def cochainSpectralPageOneEquiv (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    (j p : ℕ) : cochainSpectralPage Ψ d 1 j p ≃ₗ[R] gradedCochainH Ψ d hd_filt j p :=
  let φ : cochainApproxCycle Ψ d 1 j p →ₗ[R] LinearMap.ker (gradedDiff Ψ d hd_filt j p) :=
    { toFun := fun z ↦ ⟨modulePrincipalSymbol (Ψ j) p ⟨z.1, z.2.1⟩, by
        rw [LinearMap.mem_ker, gradedDiff_principalSymbol, modulePrincipalSymbol_eq_zero_iff]
        exact ((SetLike.ext_iff.mp (cochainApproxCycle_one_eq Ψ d j p) z.1).mp z.2).2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (modulePrincipalSymbol (Ψ j) p)
        ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (modulePrincipalSymbol (Ψ j) p) r ⟨a.1, a.2.1⟩) }
  let ψ := ((gradedCoboundary Ψ d hd_filt j p).comap
    (LinearMap.ker (gradedDiff Ψ d hd_filt j p)).subtype).mkQ.comp φ
  have hker : LinearMap.ker ψ =
      (cochainApproxBoundary Ψ d 1 j p).comap (cochainApproxCycle Ψ d 1 j p).subtype := by
    ext z; simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    exact mem_gradedCoboundary_iff_mem_approxBoundary Ψ d hd_filt j p z
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective
    ((Submodule.Quotient.mk_surjective _).comp fun ⟨u, hu⟩ ↦ by
      obtain ⟨x, rfl⟩ := modulePrincipalSymbol_surjective (Ψ j) p u
      rw [LinearMap.mem_ker, gradedDiff_principalSymbol, modulePrincipalSymbol_eq_zero_iff] at hu
      exact ⟨⟨x.1, by rw [cochainApproxCycle_one_eq]; exact ⟨x.2, hu⟩⟩, rfl⟩))

/-- For `1 ≤ r`, if `cochainSpectralPage Ψ d r j p` is subsingleton then so is `r + 1`. -/
theorem subsingleton_cochainSpectralPage_succ (Ψ : ∀ j, ℕ → Submodule R (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    (d : ∀ j, C j →ₗ[A] C (j + 1)) {r : ℕ} (hr : 1 ≤ r) (j p : ℕ)
    (hsub : Subsingleton (cochainSpectralPage Ψ d r j p)) :
    Subsingleton (cochainSpectralPage Ψ d (r + 1) j p) := by
  have hZ := cochainApproxCycle_antitone (moduleMono (Ψ (j + 1))) d (Nat.le_succ r) p
  have hB := cochainApproxBoundary_mono (fun k ↦ moduleMono (Ψ k)) d hr (Nat.le_succ r) j p
  refine ⟨fun x y ↦ ?_⟩; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hab : (Submodule.Quotient.mk ⟨a.1, hZ a.2⟩ : cochainSpectralPage Ψ d r j p) =
      Submodule.Quotient.mk ⟨b.1, hZ b.2⟩ := Subsingleton.elim _ _
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply] at hab ⊢; exact hB hab

private lemma graded_cochainHFiltration_equiv (Ψ : ∀ j, ℕ → Submodule R (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0) (j p : ℕ) :
    Nonempty (GradedModulePiece (cochainHFiltration Ψ d j) p ≃ₗ[R]
      ((LinearMap.ker ((d j).restrictScalars R) ⊓ Ψ j p : Submodule R (C j)) ⧸
        (modulePrev (Ψ j) p ⊔ (cochainCoboundary d j).restrictScalars R).comap
          (LinearMap.ker ((d j).restrictScalars R) ⊓ Ψ j p).subtype)) := by
  let Z := LinearMap.ker (d j); let B := (cochainCoboundary d j).comap Z.subtype
  let Zp := LinearMap.ker ((d j).restrictScalars R) ⊓ Ψ j p
  let φ : Zp →ₗ[R] cochainHFiltration Ψ d j p :=
    { toFun := fun z ↦ ⟨B.mkQ ⟨z.1, z.2.1⟩,
        (mem_cochainHFiltration_iff Ψ d j p _).mpr ⟨⟨z.1, z.2.1⟩, z.2.2, rfl⟩⟩
      map_add' := fun a b ↦ Subtype.ext (B.mkQ.map_add ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩)
      map_smul' := fun r z ↦ Subtype.ext <| by
        change B.mkQ ⟨r • z.1, _⟩ = r • B.mkQ ⟨z.1, z.2.1⟩
        rw [show (⟨r • z.1, (Zp.smul_mem r z.2).1⟩ : Z) = algebraMap R A r • ⟨z.1, z.2.1⟩
          from Subtype.ext (algebraMap_smul A r z.1).symm, B.mkQ.map_smul, algebraMap_smul] }
  let ψ := (modulePrincipalSymbol (cochainHFiltration Ψ d j) p).comp φ
  have hmk (u v : Z) : B.mkQ u = B.mkQ v ↔ u.1 - v.1 ∈ cochainCoboundary d j := by
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.subtype_apply, AddSubgroupClass.coe_sub]
  have hker : LinearMap.ker ψ =
      (modulePrev (Ψ j) p ⊔ (cochainCoboundary d j).restrictScalars R).comap Zp.subtype := by
    ext z; simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply,
      modulePrincipalSymbol_eq_zero_iff, Submodule.mem_comap, Submodule.subtype_apply]
    change B.mkQ ⟨z.1, z.2.1⟩ ∈ modulePrev (cochainHFiltration Ψ d j) p ↔ _
    cases p with | zero => simp [modulePrev_zero, B] | succ p' =>
      rw [modulePrev_succ, modulePrev_succ, mem_cochainHFiltration_iff, Submodule.mem_sup]
      exact ⟨fun ⟨y, hyΨ, hy⟩ ↦ ⟨y.1, hyΨ, z.1 - y.1, (Submodule.restrictScalars_mem R _ _).mpr
          (by simpa only [neg_sub] using neg_mem ((hmk _ _).mp hy)), by abel⟩,
        fun ⟨m, hmΨ, b, hbB, hmb⟩ ↦ ⟨⟨m, (show z.1 - b = m by rw [← hmb]; abel) ▸
          Z.sub_mem z.2.1 (cochainCoboundary_le_ker hd_comp j hbB)⟩, hmΨ,
          (hmk _ _).mpr <| (show m - z.1 = -b by rw [← hmb]; abel) ▸ neg_mem hbB⟩⟩
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective
    ((modulePrincipalSymbol_surjective (cochainHFiltration Ψ d j) p).comp fun ⟨u, hu⟩ ↦
      let ⟨⟨x, hxZ⟩, hxΨ, hxu⟩ := (mem_cochainHFiltration_iff Ψ d j p u).mp hu
      ⟨⟨x, hxZ, hxΨ⟩, Subtype.ext hxu⟩))).symm⟩

/-- Explicit shift version of Artin–Rees stabilization (`r := max r₁ r₂ + 1`). -/
noncomputable def cochainSpectralPageEquivOfShift (Ψ : ∀ j, ℕ → Submodule R (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0) (j p r₁ r₂ : ℕ)
    (hr₁ : ∀ n : ℕ, LinearMap.range ((d j).restrictScalars R) ⊓ Ψ (j + 1) n ≤
      (Ψ j (n + r₁)).map ((d j).restrictScalars R))
    (hr₂ : ∀ n : ℕ, (cochainCoboundary d j).restrictScalars R ⊓ Ψ j n ≤
      match j with | 0 => ⊥ | j' + 1 => (Ψ j' (n + r₂)).map ((d j').restrictScalars R)) :
    GradedModulePiece (cochainHFiltration Ψ d j) p ≃ₗ[R]
      cochainSpectralPage Ψ d (max r₁ r₂ + 1) j p := by
  let r := max r₁ r₂ + 1; let Zp := LinearMap.ker ((d j).restrictScalars R) ⊓ Ψ j p
  let Mp := modulePrev (Ψ j) p; let Bj := (cochainCoboundary d j).restrictScalars R
  have hMp_le : Mp ≤ Ψ j p := by cases p with
    | zero => dsimp only [Mp]; rw [modulePrev_zero]; exact bot_le
    | succ p' => dsimp only [Mp]; rw [modulePrev_succ]; exact moduleMono (Ψ j) (Nat.le_succ p')
  have hZp_le_Zr : Zp ≤ cochainApproxCycle Ψ d r j p := fun x hx ↦
    (mem_cochainApproxCycle_iff _ _ _ _ _ _).mpr ⟨hx.2, if hrp : r ≤ p then
      Or.inl ⟨hrp, (show d j x = 0 from hx.1).symm ▸ zero_mem _⟩ else Or.inr ⟨hrp, hx.1⟩⟩
  let q := ((cochainApproxBoundary Ψ d r j p).comap (cochainApproxCycle Ψ d r j p).subtype).mkQ
  let θ : Zp →ₗ[R] cochainSpectralPage Ψ d r j p := q.comp (Submodule.inclusion hZp_le_Zr)
  have hθ_surj : Function.Surjective θ := fun u ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have hx := (mem_cochainApproxCycle_iff _ _ _ _ _ _).mp x.2
    rcases hx.2 with ⟨hrp, hdx⟩ | ⟨_, hdx0⟩
    · obtain ⟨y, hyΨ, hdy⟩ := hr₁ (p - r) ⟨⟨x.1, rfl⟩, hdx⟩
      have hy_Mp : y ∈ Mp := by
        obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ p)
        dsimp only [Mp]; rw [modulePrev_succ]; exact moduleMono (Ψ j) (by omega) hyΨ
      have hdx0 : d j (x.1 - y) = 0 := by change d j y = d j x.1 at hdy; rw [map_sub, hdy, sub_self]
      have hxy : x.1 - y ∈ Zp := ⟨hdx0, (Ψ j p).sub_mem hx.1 (hMp_le hy_Mp)⟩
      refine ⟨⟨x.1 - y, hxy⟩, ?_⟩; change q ⟨x.1 - y, hZp_le_Zr hxy⟩ = q x
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.subtype_apply]
      change (x.1 - y) - x.1 ∈ cochainApproxBoundary Ψ d r j p
      rw [show (x.1 - y) - x.1 = -y by abel]; exact Submodule.mem_sup_left (neg_mem hy_Mp)
    · exact ⟨⟨x.1, hdx0, hx.1⟩, rfl⟩
  have hB_eq : cochainApproxBoundary Ψ d r j p = Mp ⊔ (Bj ⊓ Ψ j p) := by cases j with
    | zero => rw [cochainApproxBoundary_zero]; dsimp [Mp, Bj]; simp
    | succ j' =>
      rw [cochainApproxBoundary_succ, map_cochainApproxCycle_prev_eq Ψ d (by omega : 1 ≤ r) j' p]
      congr 1; exact le_antisymm
        (inf_le_inf_right _ (Submodule.map_le_iff_le_comap.mpr fun y _ ↦ ⟨y, rfl⟩))
        (le_inf ((hr₂ p).trans (Submodule.map_mono (moduleMono (Ψ j') (by omega)))) inf_le_right)
  have hker : LinearMap.ker θ = (Mp ⊔ Bj).comap Zp.subtype := by
    ext z; simp only [θ, q, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_inclusion, hB_eq, Submodule.mem_sup]
    exact ⟨fun ⟨m, hm, b, ⟨hbB, _⟩, hmb⟩ ↦ ⟨m, hm, b, hbB, hmb⟩, fun ⟨m, hm, b, hbB, hmb⟩ ↦
      ⟨m, hm, b, ⟨hbB, (show b = z.1 - m by rw [← hmb]; abel) ▸
        (Ψ j p).sub_mem z.2.2 (hMp_le hm)⟩, hmb⟩⟩
  exact (Classical.choice (graded_cochainHFiltration_equiv Ψ d hd_comp j p)).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (θ.quotKerEquivOfSurjective hθ_surj))

private lemma bounded_shift_of_range_good {M N : Type*} [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    [IsNoetherianRing (AssociatedGraded F)] (ΓM : ℕ → Submodule R M)
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)] (hM : IsGoodModuleFiltration F ΓM)
    (ΓN : ℕ → Submodule R N) [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    (hN : IsGoodModuleFiltration F ΓN) (f : M →ₗ[A] N) : ∃ d : ℕ, ∀ n : ℕ,
      LinearMap.range (f.restrictScalars R) ⊓ ΓN n ≤ (ΓM (n + d)).map (f.restrictScalars R) := by
  obtain ⟨d, hd⟩ := (areBoundedlyEquivalent_iff _ _).mp
    (areBoundedlyEquivalent_of_isGoodModuleFiltration (isGoodModuleFiltration_subspace hN
      (LinearMap.range f)) (isGoodModuleFiltration_pushforward_of_surjective hM
      f.surjective_rangeRestrict))
  refine ⟨d, fun n x hx ↦ ?_⟩
  obtain ⟨y, hy, hy_eq⟩ := (mem_pushforwardModuleFiltration_iff ΓM f.rangeRestrict (n + d) _).mp
    ((hd n).1 ((mem_pullbackModuleFiltration_iff ΓN _ n ⟨x, hx.1⟩).mpr hx.2))
  exact ⟨y, hy, congrArg Subtype.val hy_eq⟩

/-- **Artin–Rees stabilization**: `cochainSpectralPage Ψ d r j p ≃ₗ[R] gr_p H^j` for `r ≥ 1`. -/
theorem cochainSpectralPage_equiv_gradedCohomology_of_artinRees (Ψ : ∀ j, ℕ → Submodule R (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : ∀ j, IsGoodModuleFiltration F (Ψ j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0) (j : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ p : ℕ, Nonempty (GradedModulePiece (cochainHFiltration Ψ d j) p ≃ₗ[R]
      cochainSpectralPage Ψ d r j p) := by
  obtain ⟨r₁, hr₁⟩ := bounded_shift_of_range_good (Ψ j) (hgood j) (Ψ (j + 1)) (hgood (j + 1)) (d j)
  cases j with
  | zero => exact ⟨max r₁ 0 + 1, Nat.le_add_left 1 _, fun p ↦ ⟨cochainSpectralPageEquivOfShift
      (F := F) Ψ d hd_comp 0 p r₁ 0 hr₁ fun _ x hx ↦ by
        have h := hx.1; rwa [cochainCoboundary_zero] at h⟩⟩
  | succ j' =>
    obtain ⟨r₂, hr₂⟩ :=
      bounded_shift_of_range_good (Ψ j') (hgood j') (Ψ (j' + 1)) (hgood (j' + 1)) (d j')
    exact ⟨max r₁ r₂ + 1, Nat.le_add_left 1 _, fun p ↦ ⟨cochainSpectralPageEquivOfShift (F := F)
      Ψ d hd_comp (j' + 1) p r₁ r₂ hr₁ hr₂⟩⟩

/-- **Vanishing of filtered cohomology from graded cohomology vanishing**. -/
theorem subsingleton_cochainH_of_gradedCochainH_subsingleton (Ψ : ∀ j, ℕ → Submodule R (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : ∀ j, IsGoodModuleFiltration F (Ψ j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0)
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j)) (j : ℕ)
    (hvan : ∀ p : ℕ, Subsingleton (gradedCochainH Ψ d hd_filt j p)) :
    Subsingleton (cochainH d j) := by
  have hEr_sub (r : ℕ) (hr : 1 ≤ r) (p : ℕ) : Subsingleton (cochainSpectralPage Ψ d r j p) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr; induction k with
    | zero => exact ⟨fun x y ↦ (cochainSpectralPageOneEquiv Ψ d hd_filt j p).injective
        (@Subsingleton.elim _ (hvan p) _ _)⟩
    | succ k ih =>
      exact subsingleton_cochainSpectralPage_succ (F := F) Ψ d (Nat.le_add_left 1 k) j p ih
  obtain ⟨r, hr, he⟩ := cochainSpectralPage_equiv_gradedCohomology_of_artinRees Ψ hgood d hd_comp j
  have hGr_sub (p : ℕ) : Subsingleton (GradedModulePiece (cochainHFiltration Ψ d j) p) :=
    ⟨fun x y ↦ (Classical.choice (he p)).injective (@Subsingleton.elim _ (hEr_sub r hr p) _ _)⟩
  have hbot (k : ℕ) : cochainHFiltration Ψ d j k = ⊥ := by induction k with
    | zero =>
      rw [eq_bot_iff]; intro x hx
      have h0 : modulePrincipalSymbol _ 0 ⟨x, hx⟩ = 0 := @Subsingleton.elim _ (hGr_sub 0) _ _
      rwa [modulePrincipalSymbol_eq_zero_iff, modulePrev_zero] at h0
    | succ k ih =>
      rw [eq_bot_iff]; intro x hx
      have h0 : modulePrincipalSymbol _ (k + 1) ⟨x, hx⟩ = 0 := @Subsingleton.elim _ (hGr_sub _) _ _
      rwa [modulePrincipalSymbol_eq_zero_iff, modulePrev_succ, ih] at h0
  have _ := ((isGoodModuleFiltration_iff F (Ψ j)).mp (hgood j)).1; refine ⟨fun x y ↦ ?_⟩
  obtain ⟨kx, hkx⟩ := exists_mem_module (cochainHFiltration Ψ d j) x
  obtain ⟨ky, hky⟩ := exists_mem_module (cochainHFiltration Ψ d j) y
  rw [hbot kx, Submodule.mem_bot] at hkx; rw [hbot ky, Submodule.mem_bot] at hky; rw [hkx, hky]
end SpectralBoundsRing
end CochainComplex

/-! ### Dimension bounds over a field -/
section SpectralBoundsField
variable {K A : Type*} [Field K] [Ring A] [_root_.Algebra K A]
  {F : ℕ → Submodule K A} [IsRingFiltration F (prev F)]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module K (C j)] [∀ j, Module A (C j)]
  [∀ j, IsScalarTower K A (C j)]

/-- Over a field `K`, `Module.finrank K (cochainSpectralPage Ψ d r j p)` is antitone for `1 ≤ r`. -/
theorem finrank_cochainSpectralPage_antitone (Ψ : ∀ j, ℕ → Submodule K (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    (d : ∀ j, C j →ₗ[A] C (j + 1)) {r : ℕ} (hr : 1 ≤ r) (j p : ℕ) [Module.Finite K (Ψ j p)] :
    Module.finrank K (cochainSpectralPage Ψ d (r + 1) j p) ≤
      Module.finrank K (cochainSpectralPage Ψ d r j p) := by
  have hZ := cochainApproxCycle_antitone (moduleMono (Ψ (j + 1))) d (Nat.le_succ r) p
  have hB := cochainApproxBoundary_mono (fun k ↦ moduleMono (Ψ k)) d hr (Nat.le_succ r) j p
  have hfin (m : ℕ) : Module.Finite K (cochainApproxCycle Ψ d m j p) := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_left : _ ≤ Ψ j p)) (Submodule.inclusion_injective _)
  have _ := hfin r; have _ := hfin (r + 1)
  have _ : Module.Finite K (cochainSpectralPage Ψ d r j p) := Module.Finite.quotient K _
  let mid := cochainApproxCycle Ψ d (r + 1) j p ⧸
    (cochainApproxBoundary Ψ d r j p).comap (cochainApproxCycle Ψ d (r + 1) j p).subtype
  have _ : Module.Finite K mid := Module.Finite.quotient K _
  have hι_inj : Function.Injective (Submodule.mapQ _ _ (Submodule.inclusion hZ) fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
      rwa [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.coe_inclusion] : mid →ₗ[K] cochainSpectralPage Ψ d r j p) :=
    LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      simp only [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion] at hu
      rwa [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  exact le_trans (LinearMap.finrank_le_finrank_of_surjective (f := Submodule.mapQ _ _ LinearMap.id
    fun _ hx ↦ hB hx) fun u ↦ let ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ u
      ⟨Submodule.Quotient.mk a, ha⟩) (LinearMap.finrank_le_finrank_of_injective hι_inj)

/-- For all `r ≥ 1`, `finrank` of `cochainSpectralPage Ψ d r j p` is bounded by `gradedCochainH`. -/
theorem finrank_cochainSpectralPage_le_gradedCochainH (Ψ : ∀ j, ℕ → Submodule K (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    {r : ℕ} (hr : 1 ≤ r) (j p : ℕ) [Module.Finite K (Ψ j p)] :
    Module.finrank K (cochainSpectralPage Ψ d r j p) ≤
      Module.finrank K (gradedCochainH Ψ d hd_filt j p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr; induction k with
  | zero => exact (cochainSpectralPageOneEquiv Ψ d hd_filt j p).finrank_eq.le
  | succ k ih => exact le_trans (finrank_cochainSpectralPage_antitone
      (F := F) Ψ d (Nat.le_add_left 1 k) j p) ih

/-- Each graded piece of `cochainHFiltration` has `finrank` bounded by `gradedCochainH`. -/
theorem finrank_gradedPiece_cochainHFiltration_le (Ψ : ∀ j, ℕ → Submodule K (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : ∀ j, IsGoodModuleFiltration F (Ψ j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0)
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    [∀ j p, Module.Finite K (Ψ j p)] (j p : ℕ) :
    Module.finrank K (GradedModulePiece (cochainHFiltration Ψ d j) p) ≤
      Module.finrank K (gradedCochainH Ψ d hd_filt j p) := by
  obtain ⟨r, hr, he⟩ := cochainSpectralPage_equiv_gradedCohomology_of_artinRees Ψ hgood d hd_comp j
  rw [(Classical.choice (he p)).finrank_eq]; exact
    finrank_cochainSpectralPage_le_gradedCochainH (F := F) Ψ d hd_filt hr j p

private lemma finite_cochainHFiltration_step (Ψ : ∀ j, ℕ → Submodule K (C j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (j p : ℕ) [Module.Finite K (Ψ j p)] :
    Module.Finite K (cochainHFiltration Ψ d j p) := by
  let S := subspaceFiltration (Ψ j) (LinearMap.ker (d j)) p
  have _ : Module.Finite K S := Module.Finite.of_injective (f := ({
    toFun := fun x ↦ ⟨x.1.1, (mem_pullbackModuleFiltration_iff (Ψ j) _ p _).mp x.2⟩
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : S →ₗ[K] Ψ j p)) fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : Ψ j p ↦ (z : C j)) h))
  let B := (cochainCoboundary d j).comap (LinearMap.ker (d j)).subtype
  exact Module.Finite.of_surjective (f := ({
    toFun := fun x ↦ ⟨B.mkQ x.1, (mem_cochainHFiltration_iff Ψ d j p _).mpr
      ⟨x.1, (mem_pullbackModuleFiltration_iff (Ψ j) _ p _).mp x.2, rfl⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (B.mkQ.map_add _ _)
    map_smul' := fun r x ↦ Subtype.ext <| by
      change B.mkQ (r • x.1) = r • B.mkQ x.1; rw [← algebraMap_smul A r x.1,
        ← algebraMap_smul A r (B.mkQ x.1), B.mkQ.map_smul] } :
      S →ₗ[K] cochainHFiltration Ψ d j p)) fun ⟨u, hu⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := (mem_cochainHFiltration_iff Ψ d j p u).mp hu
    exact ⟨⟨x, (mem_pullbackModuleFiltration_iff (Ψ j) _ p x).mpr hx⟩, rfl⟩

/-- Each step `cochainHFiltration Ψ d j k` is finite-dim with cumulative graded `finrank` bound. -/
theorem finrank_cochainHFiltration_le_sum (Ψ : ∀ j, ℕ → Submodule K (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : ∀ j, IsGoodModuleFiltration F (Ψ j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0)
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    [∀ j p, Module.Finite K (Ψ j p)] (j k : ℕ) :
    Module.Finite K (cochainHFiltration Ψ d j k) ∧ Module.finrank K (cochainHFiltration Ψ d j k) ≤
      ∑ p ∈ Finset.range (k + 1), Module.finrank K (gradedCochainH Ψ d hd_filt j p) := by
  have hfin (m : ℕ) : Module.Finite K (cochainHFiltration Ψ d j m) :=
    finite_cochainHFiltration_step (K := K) Ψ d j m
  refine ⟨hfin k, ?_⟩; induction k with
  | zero =>
    have e₀ : GradedModulePiece (cochainHFiltration Ψ d j) 0 ≃ₗ[K] cochainHFiltration Ψ d j 0 :=
      Submodule.quotEquivOfEqBot _ (by simp [modulePrev_zero])
    rw [Finset.range_one, Finset.sum_singleton, ← e₀.finrank_eq]
    exact finrank_gradedPiece_cochainHFiltration_le Ψ hgood d hd_comp hd_filt j 0
  | succ k ih =>
    have _ := hfin (k + 1); let Γ := cochainHFiltration Ψ d j
    let S : Submodule K (Γ (k + 1)) := (modulePrev Γ (k + 1)).comap (Γ (k + 1)).subtype
    let eS : S ≃ₗ[K] Γ k :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hx := x.2; rwa [Submodule.mem_comap, Submodule.subtype_apply, modulePrev_succ] at hx⟩
        invFun := fun y ↦ ⟨⟨y.1, moduleMono Γ (Nat.le_succ k) y.2⟩, by
          rw [Submodule.mem_comap, Submodule.subtype_apply, modulePrev_succ]; exact y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hS_le := Submodule.finrank_le S
    have hquot := Submodule.finrank_quotient (R := K) (S := K) S
    rw [eS.finrank_eq] at hS_le hquot; rw [Finset.sum_range_succ, show Module.finrank K (Γ (k + 1))
      = Module.finrank K (Γ k) + Module.finrank K (GradedModulePiece Γ (k + 1)) by
        change _ = _ + Module.finrank K (Γ (k + 1) ⧸ S); omega]
    exact Nat.add_le_add ih
      (finrank_gradedPiece_cochainHFiltration_le Ψ hgood d hd_comp hd_filt j (k + 1))

/-- Polynomial-type growth bound on `cochainHFiltration Ψ d j` from cumulative graded bounds. -/
theorem finrank_cochainHFiltration_le_of_bound (Ψ : ∀ j, ℕ → Submodule K (C j))
    [∀ j, IsModuleFiltration F (prev F) (Ψ j) (modulePrev (Ψ j))]
    [IsNoetherianRing (AssociatedGraded F)] (hgood : ∀ j, IsGoodModuleFiltration F (Ψ j))
    (d : ∀ j, C j →ₗ[A] C (j + 1)) (hd_comp : ∀ j x, d (j + 1) (d j x) = 0)
    (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j))
    [∀ j p, Module.Finite K (Ψ j p)] {j B e : ℕ}
    (hbound : ∀ k : ℕ, ∑ p ∈ Finset.range (k + 1),
      Module.finrank K (gradedCochainH Ψ d hd_filt j p) ≤ B * (k + 1) ^ e) (k : ℕ) :
    Module.Finite K (cochainHFiltration Ψ d j k) ∧
      Module.finrank K (cochainHFiltration Ψ d j k) ≤ B * (k + 1) ^ e :=
  let h := finrank_cochainHFiltration_le_sum Ψ hgood d hd_comp hd_filt j k
  ⟨h.1, le_trans h.2 (hbound k)⟩
end SpectralBoundsField

/-! ### Associated graded Noetherianity of trivial filtration and concrete degeneration witness -/

/-- Associated graded of `trivialFiltration R R` is left Noetherian for Noetherian `R`. -/
theorem isNoetherianRing_associatedGraded_trivialFiltration (R : Type*) [CommRing R]
    [IsNoetherianRing R] : IsNoetherianRing (AssociatedGraded (trivialFiltration R R)) := by
  let f := algebraMap R (AssociatedGraded (trivialFiltration R R))
  refine isNoetherianRing_of_surjective R _ f fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero f⟩
  | add _ _ ih₁ ih₂ => exact ih₁.elim fun a ha ↦ ih₂.elim fun b hb ↦ ⟨a + b, by simp [ha, hb]⟩
  | of n v =>
    obtain ⟨r, rfl⟩ := principalSymbol_surjective (trivialFiltration R R) n v; cases n with
    | zero => exact ⟨r.1, by
        change f r.1 = DirectSum.lof R ℕ (GradedPiece (trivialFiltration R R)) 0 _
        rw [lof_principalSymbol]; exact (symbol_algebraMap (trivialFiltration R R) r.1).symm⟩
    | succ n' => exact ⟨0, by rw [map_zero, (principalSymbol_eq_zero_iff _ r).mpr
        (by rw [prev_succ, trivialFiltration_apply]; trivial), map_zero]⟩

private def witnessDiff (K : Type*) [Field K] : ∀ _ : ℕ, (K × K) →ₗ[K] (K × K)
  | 0 => (LinearMap.fst K K K).prod 0 | _ + 1 => 0

private def witnessFilt (K : Type*) [Field K] : ∀ _ : ℕ, ℕ → Submodule K (K × K)
  | 0, 0 => ⊥ | 0, _ + 1 => ⊤ | _ + 1, _ => ⊤

private def witnessGen (K : Type*) [Field K] : Fin 2 → K × K | 0 => (1, 0) | 1 => (0, 1)

private lemma witness_mono (K : Type*) [Field K] (j : ℕ) : Monotone (witnessFilt K j) :=
  fun p q hpq ↦ by cases j with | succ => exact le_rfl | zero => cases p with
    | zero => exact bot_le
    | succ => obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q); exact le_rfl

private lemma witness_smul (K : Type*) [Field K] (j : ℕ) :
    SetLike.GradedSMul (trivialFiltration K K) (witnessFilt K j) := ⟨fun {p q a m} _ hm ↦ by
  cases j with | succ => exact trivial | zero => cases q with
    | zero => rw [show witnessFilt K 0 0 = ⊥ from rfl, Submodule.mem_bot] at hm; simp [hm]
    | succ q' => change a • m ∈ witnessFilt K 0 (p + (q' + 1)); rw [Nat.add_succ]; exact trivial⟩

private lemma witness_isGood (K : Type*) [Field K] (j : ℕ)
    [IsModuleFiltration (trivialFiltration K K) (prev (trivialFiltration K K))
      (witnessFilt K j) (modulePrev (witnessFilt K j))] :
    IsGoodModuleFiltration (trivialFiltration K K) (witnessFilt K j) := by
  have _ : IsExhaustiveModule (witnessFilt K j) := (isExhaustiveModule_iff_forall_exists_mem
    (witness_mono K j)).mpr fun _ ↦ by cases j <;> [exact ⟨1, trivial⟩; exact ⟨0, trivial⟩]
  have htop (k n : ℕ) (hk : k ≤ n) : (⊤ : Submodule K (K × K)) ≤ ⨆ (i : Fin 2) (_ : k ≤ n),
      (trivialFiltration K K (n - k)).map ((LinearMap.toSpanSingleton K (K × K)
        (witnessGen K i)).restrictScalars K) := fun x _ ↦ by
    rw [show x = x.1 • witnessGen K 0 + x.2 • witnessGen K 1 by ext <;> simp [witnessGen]]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem (0 : Fin 2) (Submodule.mem_iSup_of_mem hk
      ⟨x.1, by rw [trivialFiltration_apply]; exact trivial, by simp⟩))
      (Submodule.mem_iSup_of_mem (1 : Fin 2) (Submodule.mem_iSup_of_mem hk
        ⟨x.2, by rw [trivialFiltration_apply]; exact trivial, by simp⟩))
  rw [isGoodModuleFiltration_iff_exists_generators]; cases j with
  | zero => refine ⟨2, fun _ ↦ 1, fun i ↦ ⟨witnessGen K i, trivial⟩, fun n ↦ by cases n with
      | zero => symm; change (⨆ (i : Fin 2) (_ : 1 ≤ 0), _) = (⊥ : Submodule K (K × K)); simp
      | succ n' => exact le_antisymm (htop 1 (n' + 1) (by omega)) le_top⟩
  | succ => exact ⟨2, fun _ ↦ 0, fun i ↦ ⟨witnessGen K i, trivial⟩,
      fun n ↦ le_antisymm (htop 0 n (Nat.zero_le n)) le_top⟩

/-- **Non-vacuity witness**: good finite-dim complex with `dim E₁ = 2 > dim E₂ = 1 = dim F₁ H⁰`. -/
theorem exists_nontrivial_cochainSpectralPage_degeneration (K : Type*) [Field K] :
    ∃ (d : ∀ _ : ℕ, (K × K) →ₗ[K] (K × K)) (Ψ : ∀ _ : ℕ, ℕ → Submodule K (K × K))
      (_ : ∀ j, IsModuleFiltration (trivialFiltration K K) (prev (trivialFiltration K K))
        (Ψ j) (modulePrev (Ψ j)))
      (hd_filt : ∀ j, IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j)),
      (∀ j x, d (j + 1) (d j x) = 0) ∧ (∀ j, IsGoodModuleFiltration (trivialFiltration K K) (Ψ j)) ∧
      (∀ j p, Module.Finite K (Ψ j p)) ∧ Module.finrank K (gradedCochainH Ψ d hd_filt 0 1) = 2 ∧
      Module.finrank K (cochainSpectralPage Ψ d 1 0 1) = 2 ∧
      Module.finrank K (cochainSpectralPage Ψ d 2 0 1) = 1 ∧ Nontrivial (cochainH d 0) ∧
      Module.finrank K (cochainHFiltration Ψ d 0 1) = 1 := by
  let d := witnessDiff K; let Ψ := witnessFilt K
  have hmod (j : ℕ) : IsModuleFiltration (trivialFiltration K K) (prev (trivialFiltration K K))
      (Ψ j) (modulePrev (Ψ j)) := let _ := witness_smul K j; isModuleFiltration (witness_mono K j)
  have hd_filt (j : ℕ) : IsFilteredLinearMap (Ψ j) (Ψ (j + 1)) (d j) :=
    (isFilteredLinearMap_iff (Ψ j) (Ψ (j + 1)) (d j)).mpr fun _ _ _ ↦ trivial
  have _ : Subsingleton (GradedModulePiece (Ψ 1) 1) := Submodule.Quotient.subsingleton_iff.mpr
    (Submodule.eq_top_iff'.mpr fun _ ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply, modulePrev_succ]; exact trivial)
  have hrank_grH01 : Module.finrank K (gradedCochainH Ψ d hd_filt 0 1) = 2 := by
    rw [(((Submodule.quotEquivOfEqBot _ (by simp)).trans (LinearEquiv.ofTop _
      (LinearMap.ker_eq_top.mpr (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)))).trans
      ((Submodule.quotEquivOfEqBot _ (by simp [modulePrev_succ, show Ψ 0 0 = ⊥ from rfl])).trans
        Submodule.topEquiv)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hker0 : LinearMap.ker (d 0) ≃ₗ[K] K :=
    { toFun := fun x ↦ x.1.2
      invFun := fun y ↦ ⟨(0, y), by rw [LinearMap.mem_ker]; ext <;> simp [d, witnessDiff]⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext (congrArg Prod.fst h).symm rfl)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he_E2 : cochainSpectralPage Ψ d 2 0 1 ≃ₗ[K] K := ((Submodule.quotEquivOfEqBot _
    (by simp [cochainApproxBoundary_zero, modulePrev_succ, show Ψ 0 0 = ⊥ from rfl])).trans
    (LinearEquiv.ofEq _ _ (by
      ext x
      simp [mem_cochainApproxCycle_iff, LinearMap.mem_ker, Ψ, witnessFilt]))).trans hker0
  have he_H0 : cochainH d 0 ≃ₗ[K] K := (Submodule.quotEquivOfEqBot _ (by simp)).trans hker0
  exact ⟨d, Ψ, hmod, hd_filt, fun j _ ↦ by cases j <;> rfl,
    fun j ↦ let _ := hmod j; witness_isGood K j,
    fun j p ↦ Module.Finite.of_injective (Ψ j p).subtype (Ψ j p).subtype_injective, hrank_grH01,
    by rw [(cochainSpectralPageOneEquiv Ψ d hd_filt 0 1).finrank_eq, hrank_grH01],
    by rw [he_E2.finrank_eq, Module.finrank_self], he_H0.toEquiv.nontrivial,
    by rw [(LinearEquiv.ofTop _ (Submodule.eq_top_iff'.mpr fun ξ ↦
      let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ξ
      hx ▸ (mem_cochainHFiltration_iff Ψ d 0 1 _).mpr ⟨x, trivial, rfl⟩)).finrank_eq,
      he_H0.finrank_eq, Module.finrank_self]⟩

end PaperLib.Algebra.Filtration
