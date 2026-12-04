module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.HigherDerivationSlice
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-!
# Weighted Homogenization for LFI Higher Derivations

This module develops arbitrary-characteristic homogenization tools for locally finite iterative
(LFI) higher derivations on `ℤ`-filtered and `ℤ`-graded algebras:

1. **Homogeneous Higher Derivations** (`Algebra.HigherDerivation.IsHomogeneousOfSlope`):
   component commutation, vanishing on non-integer shifts, kernel homogeneity, and attainment of
   `tdeg` on homogeneous components.
2. **Abstract Filtered-to-Graded Homogenization**
   (`Algebra.HigherDerivation.exists_homogenized_LFI`):
   any nontrivial LFI higher derivation `D` on a `ℤ`-filtered `K`-algebra `A` with finitely many
   weighted generators and associated `ℤ`-graded algebra `B` homogenizes (without re-indexing, in
   all characteristics) to a nontrivial homogeneous LFI higher derivation `Dh` on `B` of rational
   slope `M : ℚ`, transferring nonzero elements of `ker(D)` to nonzero leading forms in `ker(Dh)`.
3. **Weighted Homogenization on `MvPolynomial σ K`**
   (`Algebra.HigherDerivation.exists_weightedHomogenized_mvPolynomial`): specialization to
   weighted multivariate polynomial rings, transferring elements of `ker(D)` to their weighted
   leading forms in `ker(Dh)`.

## Main declarations

* `Algebra.HigherDerivation.IsHomogeneousOfSlope`
* `Algebra.HigherDerivation.IsHomogeneousOfSlope.comp_mem_kerSubalgebra`
* `Algebra.HigherDerivation.IsHomogeneousOfSlope.exists_comp_tdeg_eq`
* `Algebra.HigherDerivation.exists_homogenized_LFI`
* `Algebra.HigherDerivation.mvWeightedComp`
* `Algebra.HigherDerivation.mvWeightedLeading`
* `Algebra.HigherDerivation.exists_weightedHomogenized_mvPolynomial`
-/

@[expose] public section

namespace Algebra
namespace HigherDerivation

/-! ### 1. Homogeneous higher derivations on `ℤ`-graded algebras -/

section Homogeneous

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- A higher `K`-derivation `D` on a `ℤ`-graded `K`-algebra (specified by component projections
`comp : ℤ → B →ₗ[K] B`) is *homogeneous of rational slope `M : ℚ`* if for every `n : ℕ` and
homogeneous `b` of degree `d : ℤ`, `D n b` is homogeneous of degree `d + k` whenever `n * M = k`
for an integer `k`, and `D n b = 0` whenever `n * M` is not an integer. -/
def IsHomogeneousOfSlope (comp : ℤ → B →ₗ[K] B) (D : HigherDerivation K B) (M : ℚ) : Prop :=
  ∀ (n : ℕ) (d : ℤ) (b : B), comp d b = b →
    (∀ k : ℤ, (n : ℚ) * M = k → comp (d + k) (D n b) = D n b) ∧
    ((∀ k : ℤ, (n : ℚ) * M ≠ k) → D n b = 0)

/-- Applying a homogeneous higher derivation `D` of slope `M` commutes with component projections
up to the integer shift `k = n * M`. -/
theorem IsHomogeneousOfSlope.comp_apply {comp : ℤ → B →ₗ[K] B}
    (hcomp_idem : ∀ d b, comp d (comp d b) = comp d b)
    (hcomp_orth : ∀ d e b, d ≠ e → comp d (comp e b) = 0)
    (hcomp_sum : ∀ b : B, ∃ s : Finset ℤ, b = ∑ d ∈ s, comp d b)
    {D : HigherDerivation K B} {M : ℚ} (hHom : IsHomogeneousOfSlope comp D M)
    (n : ℕ) (k : ℤ) (hk : (n : ℚ) * M = k) (d : ℤ) (b : B) :
    comp (d + k) (D n b) = D n (comp d b) := by
  obtain ⟨s, hs⟩ := hcomp_sum b
  have hsum : D n b = ∑ e ∈ s, D n (comp e b) := by
    conv_lhs => rw [hs]
    rw [map_sum]
  rw [hsum, map_sum]
  by_cases hds : d ∈ s
  · rw [Finset.sum_eq_single d]
    · exact (hHom n d (comp d b) (hcomp_idem d b)).1 k hk
    · intro e _ hed
      have he_hom : comp (e + k) (D n (comp e b)) = D n (comp e b) :=
        (hHom n e (comp e b) (hcomp_idem e b)).1 k hk
      rw [← he_hom, hcomp_orth (d + k) (e + k) _ (by omega)]
    · intro hnot; exact absurd hds hnot
  · have hcd0 : comp d b = 0 := by
      conv_lhs => rw [hs]
      rw [map_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      exact hcomp_orth d e b (fun h ↦ hds (h ▸ he))
    rw [hcd0, map_zero]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he_hom : comp (e + k) (D n (comp e b)) = D n (comp e b) :=
      (hHom n e (comp e b) (hcomp_idem e b)).1 k hk
    rw [← he_hom, hcomp_orth (d + k) (e + k) _ fun h ↦ by
      have hde : d = e := by omega
      exact hds (hde ▸ he)]

/-- If `n * M` is not an integer, then `D n = 0` for a homogeneous higher derivation `D` of slope
`M`. -/
theorem IsHomogeneousOfSlope.apply_eq_zero_of_not_int {comp : ℤ → B →ₗ[K] B}
    (hcomp_idem : ∀ d b, comp d (comp d b) = comp d b)
    (hcomp_sum : ∀ b : B, ∃ s : Finset ℤ, b = ∑ d ∈ s, comp d b)
    {D : HigherDerivation K B} {M : ℚ} (hHom : IsHomogeneousOfSlope comp D M)
    {n : ℕ} (hni : ∀ k : ℤ, (n : ℚ) * M ≠ k) (b : B) : D n b = 0 := by
  obtain ⟨s, hs⟩ := hcomp_sum b
  rw [hs, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ (hHom n d (comp d b) (hcomp_idem d b)).2 hni

/-- The kernel subalgebra of a homogeneous higher derivation is homogeneous: if `b ∈ ker(D)`,
then every graded component `comp d b` lies in `ker(D)`. -/
theorem IsHomogeneousOfSlope.comp_mem_kerSubalgebra {comp : ℤ → B →ₗ[K] B}
    (hcomp_idem : ∀ d b, comp d (comp d b) = comp d b)
    (hcomp_orth : ∀ d e b, d ≠ e → comp d (comp e b) = 0)
    (hcomp_sum : ∀ b : B, ∃ s : Finset ℤ, b = ∑ d ∈ s, comp d b)
    {D : HigherDerivation K B} (hN : D.IsNormalized) {M : ℚ}
    (hHom : IsHomogeneousOfSlope comp D M) {b : B}
    (hb : b ∈ D.kerSubalgebra hN) (d : ℤ) : comp d b ∈ D.kerSubalgebra hN := by
  intro n hn
  by_cases hint : ∃ k : ℤ, (n : ℚ) * M = k
  · rcases hint with ⟨k, hk⟩
    rw [← hHom.comp_apply hcomp_idem hcomp_orth hcomp_sum n k hk d b, hb n hn, map_zero]
  · push Not at hint
    exact (hHom n d (comp d b) (hcomp_idem d b)).2 hint

/-- For a homogeneous locally finite higher derivation, `tdeg (comp d b) ≤ tdeg b`. -/
theorem IsHomogeneousOfSlope.tdeg_comp_le {comp : ℤ → B →ₗ[K] B}
    (hcomp_idem : ∀ d b, comp d (comp d b) = comp d b)
    (hcomp_orth : ∀ d e b, d ≠ e → comp d (comp e b) = 0)
    (hcomp_sum : ∀ b : B, ∃ s : Finset ℤ, b = ∑ d ∈ s, comp d b)
    {D : HigherDerivation K B} (hLF : D.IsLocallyFinite) {M : ℚ}
    (hHom : IsHomogeneousOfSlope comp D M) (d : ℤ) (b : B) :
    D.tdeg hLF (comp d b) ≤ D.tdeg hLF b := by
  rw [tdeg_def]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_expPolyHom]
  by_cases hint : ∃ k : ℤ, (n : ℚ) * M = k
  · rcases hint with ⟨k, hk⟩
    rw [← hHom.comp_apply hcomp_idem hcomp_orth hcomp_sum n k hk d b,
      D.apply_eq_zero_of_tdeg_lt hLF hn, map_zero]
  · push Not at hint
    exact (hHom n d (comp d b) (hcomp_idem d b)).2 hint

/-- Any element `b` of positive `tdeg` under a homogeneous normalized locally finite higher
derivation has a homogeneous component `comp d b` attaining the exact same `tdeg`. -/
theorem IsHomogeneousOfSlope.exists_comp_tdeg_eq {comp : ℤ → B →ₗ[K] B}
    (hcomp_idem : ∀ d b, comp d (comp d b) = comp d b)
    (hcomp_orth : ∀ d e b, d ≠ e → comp d (comp e b) = 0)
    (hcomp_sum : ∀ b : B, ∃ s : Finset ℤ, b = ∑ d ∈ s, comp d b)
    {D : HigherDerivation K B} (hN : D.IsNormalized) (hLF : D.IsLocallyFinite) {M : ℚ}
    (hHom : IsHomogeneousOfSlope comp D M) {b : B} (hb : 0 < D.tdeg hLF b) :
    ∃ d : ℤ, D.tdeg hLF (comp d b) = D.tdeg hLF b := by
  have hb0 : b ≠ 0 := fun h0 ↦ hb.ne' (by simp [h0])
  have hlead : D (D.tdeg hLF b) b ≠ 0 := apply_tdeg_ne_zero hN hLF hb0
  obtain ⟨s, hs⟩ := hcomp_sum b
  have hsum : D (D.tdeg hLF b) b = ∑ d ∈ s, D (D.tdeg hLF b) (comp d b) := by
    rw [congr_arg (D (D.tdeg hLF b)) hs, map_sum]
  have hex : ∃ d ∈ s, D (D.tdeg hLF b) (comp d b) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hlead (hsum.trans (Finset.sum_eq_zero hall))
  obtain ⟨d, _, hd⟩ := hex
  refine ⟨d, le_antisymm (hHom.tdeg_comp_le hcomp_idem hcomp_orth hcomp_sum hLF d b) ?_⟩
  by_contra hlt
  exact hd (D.apply_eq_zero_of_tdeg_lt hLF (Nat.lt_of_not_ge hlt))

end Homogeneous

/-! ### 2. Abstract filtered-to-graded homogenization of LFI higher derivations -/

section FilteredHomogenization

private lemma floor_add_floor_le_floor_add (x y : ℚ) :
    ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ := Int.le_floor_add x y

private lemma floor_add_floor_lt_of_not_int {x y : ℚ} {k : ℤ}
    (hxy : x + y = k) (hx : ∀ m : ℤ, x ≠ m) :
    ⌊x⌋ + ⌊y⌋ < k := by
  have h1 : (⌊x⌋ : ℚ) < x := lt_of_le_of_ne (Int.floor_le x) (fun h ↦ hx ⌊x⌋ h.symm)
  have h2 : (⌊y⌋ : ℚ) ≤ y := Int.floor_le y
  have h3 : ((⌊x⌋ + ⌊y⌋ : ℤ) : ℚ) < (k : ℚ) := by
    push_cast; linarith
  exact_mod_cast h3

private lemma floor_floor_add_lt_of_not_int {x y : ℚ} {k : ℤ}
    (hxy : x + y = k) (hy : ∀ m : ℤ, y ≠ m) :
    ⌊(⌊y⌋ : ℚ) + x⌋ < k := by
  have h1 : (⌊y⌋ : ℚ) < y := lt_of_le_of_ne (Int.floor_le y) (fun h ↦ hy ⌊y⌋ h.symm)
  have h2 : (⌊(⌊y⌋ : ℚ) + x⌋ : ℚ) ≤ (⌊y⌋ : ℚ) + x := Int.floor_le _
  have h3 : (⌊(⌊y⌋ : ℚ) + x⌋ : ℚ) < (k : ℚ) := by linarith
  exact_mod_cast h3

/-- **Abstract Filtered-to-Graded Homogenization of LFI Higher Derivations (all characteristics)**:
given a separated covering `ℤ`-filtration `F` on a `K`-algebra `A` spanned by weighted products of
finitely many generators `gen : ι → A`, an associated `ℤ`-graded `K`-algebra `B` with component
projections `comp` and leading-symbol maps `gr : F d →ₗ[K] B`, and any nontrivial LFI higher
`K`-derivation `D` on `A`, there exist a rational slope `M : ℚ` and a nontrivial homogeneous LFI
higher `K`-derivation `Dh` of slope `M` on `B` satisfying `D n a ∈ F ⌊d + n M⌋` and
`Dh n (gr d a) = gr (d + k) (D n a)` whenever `n * M = k ∈ ℤ`. -/
theorem exists_homogenized_LFI {K A B ι : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Finite ι]
    (F : ℤ → Submodule K A)
    (hF_mono : ∀ ⦃d e : ℤ⦄, d ≤ e → F d ≤ F e)
    (hF_one : (1 : A) ∈ F 0)
    (hF_mul : ∀ ⦃d e : ℤ⦄ ⦃a b : A⦄, a ∈ F d → b ∈ F e → a * b ∈ F (d + e))
    (hF_cover : ∀ a : A, ∃ d : ℤ, a ∈ F d)
    (hF_sep : ∀ a : A, a ≠ 0 → ∃ d : ℤ, a ∉ F d)
    (comp : ℤ → B →ₗ[K] B)
    (hcomp_idem : ∀ d b, comp d (comp d b) = comp d b)
    (hcomp_orth : ∀ d e b, d ≠ e → comp d (comp e b) = 0)
    (hcomp_sum : ∀ b : B, ∃ s : Finset ℤ, b = ∑ d ∈ s, comp d b)
    (hcomp_mul : ∀ d e a b, comp d a = a → comp e b = b → comp (d + e) (a * b) = a * b)
    (hcomp_one : comp 0 (1 : B) = 1)
    (gr : ∀ d : ℤ, F d →ₗ[K] B)
    (hgr_hom : ∀ d (a : F d), comp d (gr d a) = gr d a)
    (hgr_zero : ∀ d (a : F d), gr d a = 0 ↔ a.1 ∈ F (d - 1))
    (hgr_surj : ∀ d (b : B), comp d b = b → ∃ a : F d, gr d a = b)
    (hgr_mul : ∀ d e (a : F d) (b : F e),
      gr (d + e) ⟨a.1 * b.1, hF_mul a.2 b.2⟩ = gr d a * gr e b)
    (hgr_one : gr 0 ⟨1, hF_one⟩ = 1)
    (gen : ι → A) (w : ι → ℤ)
    (hgen_mem : ∀ i, gen i ∈ F (w i))
    (hF_span : ∀ d (a : A), a ∈ F d →
      a ∈ Submodule.span K { x : A | ∃ m : ι →₀ ℕ,
        (∑ i ∈ m.support, (m i : ℤ) * w i) ≤ d ∧ x = ∏ i ∈ m.support, gen i ^ m i })
    {D : HigherDerivation K A} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤) :
    ∃ (M : ℚ) (Dh : HigherDerivation K B) (hDh : Dh.IsLFI),
      Dh.kerSubalgebra hDh.1 ≠ ⊤ ∧
      IsHomogeneousOfSlope comp Dh M ∧
      (∀ (d : ℤ) (a : A), a ∈ F d → ∀ n : ℕ, D n a ∈ F ⌊(d : ℚ) + (n : ℚ) * M⌋) ∧
      (∀ (d : ℤ) (a : F d) (n : ℕ) (k : ℤ), (n : ℚ) * M = k →
        ∀ (hmem : D n a.1 ∈ F (d + k)),
        Dh n (gr d a) = gr (d + k) ⟨D n a.1, hmem⟩) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  -- Step 1: Minimal filtration degree δ(a) for nonzero a ∈ A
  have hex_deg : ∀ a : A, a ≠ 0 → ∃ d : ℤ, a ∈ F d ∧ a ∉ F (d - 1) := by
    intro a ha
    obtain ⟨d_hi, hhi⟩ := hF_cover a
    obtain ⟨d_lo, hlo⟩ := hF_sep a ha
    have hlt : d_lo < d_hi := by
      by_contra hge
      exact hlo (hF_mono (le_of_not_gt hge) hhi)
    have hexN : ∃ k : ℕ, a ∈ F (d_lo + k) := ⟨(d_hi - d_lo).toNat, by
      have : d_lo + ((d_hi - d_lo).toNat : ℤ) = d_hi := by omega
      rwa [this]⟩
    let k₀ := Nat.find hexN
    have hk₀_mem : a ∈ F (d_lo + k₀) := Nat.find_spec hexN
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rw [hk0, Nat.cast_zero, add_zero] at hk₀_mem
      exact hlo hk₀_mem
    refine ⟨d_lo + k₀, hk₀_mem, ?_⟩
    have hprev := Nat.find_min hexN (show k₀ - 1 < k₀ by omega)
    have heq : d_lo + ((k₀ - 1 : ℕ) : ℤ) = d_lo + (k₀ : ℤ) - 1 := by omega
    rwa [heq] at hprev
  -- Step 2: Some generator is not in ker(D)
  have hgen_nt : ∃ (i : ι) (n : ℕ), 1 ≤ n ∧ D n (gen i) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnt
    ext a
    simp only [Algebra.mem_top, iff_true]
    obtain ⟨d, hd⟩ := hF_cover a
    have hspan := hF_span d a hd
    refine Submodule.span_induction ?_ (Subalgebra.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Subalgebra.add_mem _ hx hy)
      (fun k _ _ hx ↦ by
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ k) hx)
      hspan
    rintro _ ⟨m, _, rfl⟩
    refine Subalgebra.prod_mem _ fun i _ ↦ Subalgebra.pow_mem _ ?_ _
    intro n hn
    exact hall i n hn
  -- Step 3: Build finite nonempty set of nonzero (i, n) pairs with 1 ≤ n ≤ tdeg (gen i)
  let Nmax : ℕ := Finset.univ.sup (fun i : ι ↦ D.tdeg hD.2.1 (gen i))
  let pairs : Finset (ι × ℕ) :=
    (Finset.univ.product (Finset.Icc 1 Nmax)).filter (fun p ↦ D p.2 (gen p.1) ≠ 0)
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨i, n, hn1, hne⟩ := hgen_nt
    have hn_le : n ≤ Nmax := by
      have h1 : n ≤ D.tdeg hD.2.1 (gen i) := by
        by_contra hgt
        exact hne (D.apply_eq_zero_of_tdeg_lt hD.2.1 (Nat.lt_of_not_ge hgt))
      exact h1.trans (Finset.le_sup (f := fun j : ι ↦ D.tdeg hD.2.1 (gen j)) (Finset.mem_univ i))
    exact ⟨(i, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ i, Finset.mem_Icc.mpr ⟨hn1, hn_le⟩⟩, hne⟩⟩
  let degOf : A → ℤ := fun a ↦ if h : a ≠ 0 then Classical.choose (hex_deg a h) else 0
  have hdeg_eq : ∀ a (ha : a ≠ 0), degOf a = Classical.choose (hex_deg a ha) := fun a ha ↦ by
    simp [degOf, ha]
  have hdeg_mem : ∀ a (ha : a ≠ 0), a ∈ F (degOf a) := fun a ha ↦ by
    rw [hdeg_eq a ha]; exact (Classical.choose_spec (hex_deg a ha)).1
  have hdeg_nmem : ∀ a (ha : a ≠ 0), a ∉ F (degOf a - 1) := fun a ha ↦ by
    rw [hdeg_eq a ha]; exact (Classical.choose_spec (hex_deg a ha)).2
  let slopeOf : ι × ℕ → ℚ := fun p ↦ ((degOf (D p.2 (gen p.1)) - w p.1 : ℤ) : ℚ) / (p.2 : ℚ)
  let M : ℚ := pairs.sup' hpairs_ne slopeOf
  -- Step 4: Slope bound on generators, monomials, and all of F d
  have hbound_gen : ∀ (i : ι) (n : ℕ), D n (gen i) ∈ F ⌊(w i : ℚ) + (n : ℚ) * M⌋ := by
    intro i n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_mul, add_zero, Int.floor_intCast, hD.1.apply_zero]
      exact hgen_mem i
    · rcases eq_or_ne (D n (gen i)) 0 with h0 | hne
      · rw [h0]; exact (F _).zero_mem
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hn_le : n ≤ Nmax := by
          have h1 : n ≤ D.tdeg hD.2.1 (gen i) := by
            by_contra hgt
            exact hne (D.apply_eq_zero_of_tdeg_lt hD.2.1 (Nat.lt_of_not_ge hgt))
          exact h1.trans (Finset.le_sup (f := fun j ↦ D.tdeg hD.2.1 (gen j)) (Finset.mem_univ i))
        have hmem_p : (i, n) ∈ pairs := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_Icc.mpr ⟨hn1, hn_le⟩⟩, hne⟩
        have hle_M : slopeOf (i, n) ≤ M := Finset.le_sup' slopeOf hmem_p
        have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
        have hle_q : (degOf (D n (gen i)) : ℚ) ≤ (w i : ℚ) + (n : ℚ) * M := by
          dsimp only [slopeOf] at hle_M
          have hmul := (div_le_iff₀ hn_pos).mp hle_M
          push_cast at hmul
          linarith
        have hle_z : degOf (D n (gen i)) ≤ ⌊(w i : ℚ) + (n : ℚ) * M⌋ := Int.le_floor.mpr hle_q
        exact hF_mono hle_z (hdeg_mem _ hne)
  have hbound_mul : ∀ {d e : ℤ} {a b : A},
      (∀ n : ℕ, D n a ∈ F ⌊(d : ℚ) + (n : ℚ) * M⌋) →
      (∀ n : ℕ, D n b ∈ F ⌊(e : ℚ) + (n : ℚ) * M⌋) →
      ∀ n : ℕ, D n (a * b) ∈ F ⌊((d + e : ℤ) : ℚ) + (n : ℚ) * M⌋ := by
    intro d e a b ha hb n
    rw [D.apply_mul]
    refine Submodule.sum_mem _ fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    have hprod := hF_mul (ha ij.1) (hb ij.2)
    refine hF_mono ?_ hprod
    calc ⌊(d : ℚ) + (ij.1 : ℚ) * M⌋ + ⌊(e : ℚ) + (ij.2 : ℚ) * M⌋
        ≤ ⌊((d : ℚ) + (ij.1 : ℚ) * M) + ((e : ℚ) + (ij.2 : ℚ) * M)⌋ :=
          floor_add_floor_le_floor_add _ _
      _ = ⌊((d + e : ℤ) : ℚ) + (n : ℚ) * M⌋ := by
          congr 1; push_cast [← hij]; ring
  have hbound_pow : ∀ (i : ι) (k : ℕ) (n : ℕ),
      D n (gen i ^ k) ∈ F ⌊(((k : ℤ) * w i : ℤ) : ℚ) + (n : ℚ) * M⌋ := by
    intro i k
    induction k with
    | zero =>
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [pow_zero, Nat.cast_zero, zero_mul, Int.cast_zero, add_zero, Int.floor_zero,
          hD.1.apply_zero]
        exact hF_one
      · rw [pow_zero, D.apply_one]; simp [hn0]
    | succ k ih =>
      intro n
      rw [pow_succ]
      have h := hbound_mul ih (hbound_gen i) n
      have heq : ((k : ℤ) * w i + w i : ℤ) = ((k + 1 : ℕ) : ℤ) * w i := by push_cast; ring
      rwa [heq] at h
  have hbound : ∀ (d : ℤ) (a : A), a ∈ F d → ∀ n : ℕ, D n a ∈ F ⌊(d : ℚ) + (n : ℚ) * M⌋ := by
    intro d a ha n
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact (F _).zero_mem)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact (F _).add_mem hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact (F _).smul_mem c hx)
      (hF_span d a ha)
    rintro _ ⟨m, hm_le, rfl⟩
    have hprod : ∀ (s : Finset ι) (n : ℕ),
        D n (∏ i ∈ s, gen i ^ m i) ∈
          F ⌊((∑ i ∈ s, (m i : ℤ) * w i : ℤ) : ℚ) + (n : ℚ) * M⌋ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro k
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [Finset.prod_empty, Finset.sum_empty, Int.cast_zero, Nat.cast_zero, zero_mul,
            add_zero, Int.floor_zero, hD.1.apply_zero]
          exact hF_one
        · rw [Finset.prod_empty, D.apply_one]; simp [hk0]
      | @insert a s has ih =>
        intro k
        rw [Finset.prod_insert has, Finset.sum_insert has]
        exact hbound_mul (hbound_pow a (m a)) ih k
    refine hF_mono ?_ (hprod m.support n)
    exact Int.floor_mono (by gcongr)
  -- Step 5: Construct homogeneous maps Dh_n on B via component sums
  -- First define the action on a single degree d when n * M = k : ℤ
  have hcomp_lift_unique : ∀ (n : ℕ) (k : ℤ) (hk : (n : ℚ) * M = k) (d : ℤ) (a₁ a₂ : F d),
      gr d a₁ = gr d a₂ →
      gr (d + k) ⟨D n a₁.1, by
        have h := hbound d a₁.1 a₁.2 n
        rwa [hk, ← Int.cast_add, Int.floor_intCast] at h⟩ =
      gr (d + k) ⟨D n a₂.1, by
        have h := hbound d a₂.1 a₂.2 n
        rwa [hk, ← Int.cast_add, Int.floor_intCast] at h⟩ := by
    intro n k hk d a₁ a₂ heq
    have hdiff : gr d (a₁ - a₂) = 0 := by rw [map_sub, heq, sub_self]
    have hmem_prev : a₁.1 - a₂.1 ∈ F (d - 1) := (hgr_zero d (a₁ - a₂)).mp hdiff
    have hD_prev : D n (a₁.1 - a₂.1) ∈ F (d + k - 1) := by
      have h := hbound (d - 1) (a₁.1 - a₂.1) hmem_prev n
      have hfl : ⌊((d - 1 : ℤ) : ℚ) + (n : ℚ) * M⌋ = d + k - 1 := by
        rw [hk]; push_cast; rw [show (d : ℚ) - 1 + k = ((d + k - 1 : ℤ) : ℚ) by push_cast; ring,
          Int.floor_intCast]
      rwa [hfl] at h
    have hsub0 : gr (d + k) ⟨D n (a₁.1 - a₂.1), hF_mono (by omega) hD_prev⟩ = 0 :=
      (hgr_zero (d + k) _).mpr hD_prev
    have hsub_eq : (⟨D n (a₁.1 - a₂.1), hF_mono (by omega) hD_prev⟩ : F (d + k)) =
        ⟨D n a₁.1, by
          have h := hbound d a₁.1 a₁.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at h⟩ -
        ⟨D n a₂.1, by
          have h := hbound d a₂.1 a₂.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at h⟩ := by
      apply Subtype.ext; exact map_sub (D n) a₁.1 a₂.1
    rw [hsub_eq, map_sub, sub_eq_zero] at hsub0
    exact hsub0
  let liftDeg : ∀ (n : ℕ) (d : ℤ) (b : B), B := fun n d b ↦
    if h : ∃ k : ℤ, (n : ℚ) * M = k then
      let k := Classical.choose h
      have hk : (n : ℚ) * M = k := Classical.choose_spec h
      let a : F d := Classical.choose (hgr_surj d (comp d b) (hcomp_idem d b))
      gr (d + k) ⟨D n a.1, by
        have hm := hbound d a.1 a.2 n
        rwa [hk, ← Int.cast_add, Int.floor_intCast] at hm⟩
    else 0
  have hgr_congr : ∀ {d₁ d₂ : ℤ} (_ : d₁ = d₂) (a : F d₁) (b : F d₂),
      a.1 = b.1 → gr d₁ a = gr d₂ b := by
    rintro d _ rfl ⟨a, ha⟩ ⟨b, hb⟩ h
    congr 1; exact Subtype.ext h
  have hlift_gr : ∀ (n : ℕ) (k : ℤ) (hk : (n : ℚ) * M = k) (d : ℤ) (a : F d)
      (hmem : D n a.1 ∈ F (d + k)),
      liftDeg n d (gr d a) = gr (d + k) ⟨D n a.1, hmem⟩ := by
    intro n k hk d a hmem
    have hex : ∃ k' : ℤ, (n : ℚ) * M = k' := ⟨k, hk⟩
    simp only [liftDeg, hex, ↓reduceDIte]
    have hk' : Classical.choose hex = k :=
      Int.cast_injective ((Classical.choose_spec hex).symm.trans hk)
    generalize_proofs hsurj hmem'
    revert hmem'
    rw [hk']
    intro hmem'
    exact hcomp_lift_unique n k hk d _ a (by rw [Classical.choose_spec hsurj, hgr_hom])
  have hlift_zero_of_comp_zero : ∀ n d b, comp d b = 0 → liftDeg n d b = 0 := by
    intro n d b h0
    by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
    · have hex' := hex
      rcases hex' with ⟨k, hk⟩
      have hzero_gr : gr d (0 : F d) = comp d b := by rw [map_zero, h0]
      simp only [liftDeg, hex, ↓reduceDIte]
      have hk' : Classical.choose hex = k :=
        Int.cast_injective ((Classical.choose_spec hex).symm.trans hk)
      generalize_proofs hsurj hmem'
      revert hmem'
      rw [hk']
      intro hmem'
      have hspec : gr d (Classical.choose hsurj) = gr d (0 : F d) := by
        rw [Classical.choose_spec hsurj, hzero_gr]
      rw [hcomp_lift_unique n k hk d _ 0 hspec]
      exact (hgr_congr rfl _ (0 : F (d + k)) (map_zero (D n))).trans (map_zero _)
    · simp only [liftDeg, hex, ↓reduceDIte]
  have hlift_comp : ∀ n d b, liftDeg n d (comp d b) = liftDeg n d b := by
    intro n d b
    by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
    · have hex' := hex
      rcases hex' with ⟨k, hk⟩
      obtain ⟨a, ha⟩ := hgr_surj d (comp d b) (hcomp_idem d b)
      have h1 := hlift_gr n k hk d a (by
        have hm := hbound d a.1 a.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at hm)
      rw [ha] at h1
      rw [h1]
      simp only [liftDeg, hex, ↓reduceDIte]
      have hk' : Classical.choose hex = k :=
        Int.cast_injective ((Classical.choose_spec hex).symm.trans hk)
      generalize_proofs _ hsurj hmem'
      revert hmem'
      rw [hk']
      intro hmem'
      exact (hcomp_lift_unique n k hk d _ a (by rw [Classical.choose_spec hsurj, ha])).symm
    · simp only [liftDeg, hex, ↓reduceDIte]
  have hlift_add : ∀ n d b₁ b₂, liftDeg n d (b₁ + b₂) = liftDeg n d b₁ + liftDeg n d b₂ := by
    intro n d b₁ b₂
    by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
    · rcases hex with ⟨k, hk⟩
      obtain ⟨a₁, ha₁⟩ := hgr_surj d (comp d b₁) (hcomp_idem d b₁)
      obtain ⟨a₂, ha₂⟩ := hgr_surj d (comp d b₂) (hcomp_idem d b₂)
      have ha12 : gr d (a₁ + a₂) = comp d (b₁ + b₂) := by rw [map_add, map_add, ha₁, ha₂]
      rw [← hlift_comp n d (b₁ + b₂), ← ha12, ← hlift_comp n d b₁, ← ha₁,
        ← hlift_comp n d b₂, ← ha₂]
      have hm1 : D n a₁.1 ∈ F (d + k) := by
        have hm := hbound d a₁.1 a₁.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at hm
      have hm2 : D n a₂.1 ∈ F (d + k) := by
        have hm := hbound d a₂.1 a₂.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at hm
      have hm12 : D n (a₁ + a₂).1 ∈ F (d + k) := by
        change D n (a₁.1 + a₂.1) ∈ F (d + k); rw [map_add]; exact (F _).add_mem hm1 hm2
      rw [hlift_gr n k hk d (a₁ + a₂) hm12, hlift_gr n k hk d a₁ hm1, hlift_gr n k hk d a₂ hm2,
        ← map_add]
      congr 1; apply Subtype.ext; exact map_add (D n) a₁.1 a₂.1
    · simp only [liftDeg, hex, ↓reduceDIte, add_zero]
  have hlift_smul : ∀ n d (c : K) b, liftDeg n d (c • b) = c • liftDeg n d b := by
    intro n d c b
    by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
    · rcases hex with ⟨k, hk⟩
      obtain ⟨a, ha⟩ := hgr_surj d (comp d b) (hcomp_idem d b)
      have hac : gr d (c • a) = comp d (c • b) := by rw [map_smul, map_smul, ha]
      rw [← hlift_comp n d (c • b), ← hac, ← hlift_comp n d b, ← ha]
      have hm : D n a.1 ∈ F (d + k) := by
        have h := hbound d a.1 a.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at h
      have hmc : D n (c • a).1 ∈ F (d + k) := by
        change D n (c • a.1) ∈ F (d + k); rw [map_smul]; exact (F _).smul_mem c hm
      rw [hlift_gr n k hk d (c • a) hmc, hlift_gr n k hk d a hm, ← map_smul]
      congr 1; apply Subtype.ext; exact map_smul (D n) c a.1
    · simp only [liftDeg, hex, ↓reduceDIte, smul_zero]
  -- Define Dh n b = ∑ d ∈ s, liftDeg n d b for any s with b = ∑ d ∈ s, comp d b
  have hsum_indep : ∀ (n : ℕ) (b : B) (s : Finset ℤ),
      b = ∑ d ∈ s, comp d b →
      ∀ (t : Finset ℤ), b = ∑ d ∈ t, comp d b →
      ∑ d ∈ s, liftDeg n d b = ∑ d ∈ t, liftDeg n d b := by
    intro n b s hs t ht
    have hcomp_out : ∀ (u : Finset ℤ), b = ∑ d ∈ u, comp d b →
        ∀ d, d ∉ u → comp d b = 0 := by
      intro u hu d hd
      conv_lhs => rw [hu]
      rw [map_sum]
      exact Finset.sum_eq_zero fun e he ↦ hcomp_orth d e b (fun h ↦ hd (h ▸ he))
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_union_left (s₂ := t))
      (fun d hd ↦ hlift_zero_of_comp_zero n d b (hcomp_out s hs d (Finset.mem_sdiff.mp hd).2))
      (fun _ _ ↦ rfl) |>.trans ?_
    exact (Finset.sum_subset_zero_on_sdiff (Finset.subset_union_right (s₁ := s))
      (fun d hd ↦ hlift_zero_of_comp_zero n d b (hcomp_out t ht d (Finset.mem_sdiff.mp hd).2))
      (fun _ _ ↦ rfl)).symm
  let Dhfun : ℕ → B → B := fun n b ↦
    ∑ d ∈ Classical.choose (hcomp_sum b), liftDeg n d b
  have hDh_sum : ∀ n b (s : Finset ℤ), b = ∑ d ∈ s, comp d b →
      Dhfun n b = ∑ d ∈ s, liftDeg n d b := fun n b s hs ↦
    hsum_indep n b _ (Classical.choose_spec (hcomp_sum b)) s hs
  have hDh_hom_eq : ∀ n d b, comp d b = b → Dhfun n b = liftDeg n d b := by
    intro n d b hb
    rw [hDh_sum n b {d} (by simp [hb]), Finset.sum_singleton]
  have hDh_gr : ∀ (n : ℕ) (k : ℤ) (hk : (n : ℚ) * M = k) (d : ℤ) (a : F d)
      (hmem : D n a.1 ∈ F (d + k)),
      Dhfun n (gr d a) = gr (d + k) ⟨D n a.1, hmem⟩ := by
    intro n k hk d a hmem
    rw [hDh_hom_eq n d (gr d a) (hgr_hom d a)]
    exact hlift_gr n k hk d a hmem
  have hDh_add : ∀ n b₁ b₂, Dhfun n (b₁ + b₂) = Dhfun n b₁ + Dhfun n b₂ := by
    intro n b₁ b₂
    obtain ⟨s₁, hs₁⟩ := hcomp_sum b₁
    obtain ⟨s₂, hs₂⟩ := hcomp_sum b₂
    let s := s₁ ∪ s₂
    have hs1 : b₁ = ∑ d ∈ s, comp d b₁ := by
      refine hs₁.trans (Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ ?_)
      rw [congr_arg (comp d) hs₁, map_sum]
      exact Finset.sum_eq_zero fun e he ↦ hcomp_orth d e b₁ (fun h ↦ hd (h ▸ he))
    have hs2 : b₂ = ∑ d ∈ s, comp d b₂ := by
      refine hs₂.trans (Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ ?_)
      rw [congr_arg (comp d) hs₂, map_sum]
      exact Finset.sum_eq_zero fun e he ↦ hcomp_orth d e b₂ (fun h ↦ hd (h ▸ he))
    have hs12 : b₁ + b₂ = ∑ d ∈ s, comp d (b₁ + b₂) := by
      calc b₁ + b₂ = (∑ d ∈ s, comp d b₁) + ∑ d ∈ s, comp d b₂ := congr_arg₂ (· + ·) hs1 hs2
        _ = ∑ d ∈ s, (comp d b₁ + comp d b₂) := (Finset.sum_add_distrib).symm
        _ = ∑ d ∈ s, comp d (b₁ + b₂) :=
          Finset.sum_congr rfl fun d _ ↦ (map_add (comp d) b₁ b₂).symm
    rw [hDh_sum n (b₁ + b₂) s hs12, hDh_sum n b₁ s hs1, hDh_sum n b₂ s hs2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ hlift_add n d b₁ b₂
  have hDh_smul : ∀ n (c : K) b, Dhfun n (c • b) = c • Dhfun n b := by
    intro n c b
    obtain ⟨s, hs⟩ := hcomp_sum b
    have hsc : c • b = ∑ d ∈ s, comp d (c • b) := by
      calc c • b = c • ∑ d ∈ s, comp d b := congr_arg (c • ·) hs
        _ = ∑ d ∈ s, c • comp d b := Finset.smul_sum
        _ = ∑ d ∈ s, comp d (c • b) :=
          Finset.sum_congr rfl fun d _ ↦ (map_smul (comp d) c b).symm
    rw [hDh_sum n (c • b) s hsc, hDh_sum n b s hs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ hlift_smul n d c b
  have hDh_one : ∀ n, 1 ≤ n → Dhfun n (1 : B) = 0 := by
    intro n hn
    have h10 : D n (1 : A) = 0 := by rw [D.apply_one]; simp [show n ≠ 0 by omega]
    by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
    · rcases hex with ⟨k, hk⟩
      rw [← hgr_one, hDh_gr n k hk 0 ⟨1, hF_one⟩ (by rw [h10]; exact (F _).zero_mem)]
      exact (hgr_congr rfl _ (0 : F (0 + k)) h10).trans (map_zero _)
    · rw [hDh_hom_eq n 0 1 hcomp_one]
      simp only [liftDeg, hex, ↓reduceDIte]
  -- Leibniz on homogeneous elements, then extend by bilinearity
  have hDh_leibniz_hom : ∀ (n : ℕ) (d e : ℤ) (b₁ b₂ : B),
      comp d b₁ = b₁ → comp e b₂ = b₂ →
      Dhfun n (b₁ * b₂) = ∑ ij ∈ Finset.antidiagonal n, Dhfun ij.1 b₁ * Dhfun ij.2 b₂ := by
    intro n d e b₁ b₂ hb₁ hb₂
    obtain ⟨a₁, ha₁⟩ := hgr_surj d b₁ hb₁
    obtain ⟨a₂, ha₂⟩ := hgr_surj e b₂ hb₂
    subst ha₁; subst ha₂
    by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
    · rcases hex with ⟨k, hk⟩
      have hm12 : D n (a₁.1 * a₂.1) ∈ F (d + e + k) := by
        have hm := hbound (d + e) (a₁.1 * a₂.1) (hF_mul a₁.2 a₂.2) n
        have hfl : ⌊((d + e : ℤ) : ℚ) + (n : ℚ) * M⌋ = d + e + k := by
          rw [hk, ← Int.cast_add, Int.floor_intCast]
        rwa [hfl] at hm
      rw [← hgr_mul d e a₁ a₂, hDh_gr n k hk (d + e) ⟨a₁.1 * a₂.1, hF_mul a₁.2 a₂.2⟩ hm12]
      have hterm : ∀ ij ∈ Finset.antidiagonal n,
          ∃ hmem : D ij.1 a₁.1 * D ij.2 a₂.1 ∈ F (d + e + k),
          gr (d + e + k) ⟨D ij.1 a₁.1 * D ij.2 a₂.1, hmem⟩ =
            Dhfun ij.1 (gr d a₁) * Dhfun ij.2 (gr e a₂) := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        have hfl_le : ⌊(d : ℚ) + (ij.1 : ℚ) * M⌋ + ⌊(e : ℚ) + (ij.2 : ℚ) * M⌋ ≤ d + e + k := by
          have hle := floor_add_floor_le_floor_add ((d : ℚ) + (ij.1 : ℚ) * M)
            ((e : ℚ) + (ij.2 : ℚ) * M)
          have heq : ((d : ℚ) + (ij.1 : ℚ) * M) + ((e : ℚ) + (ij.2 : ℚ) * M) =
              ((d + e + k : ℤ) : ℚ) := by
            push_cast [← hk, ← hij]; ring
          rwa [heq, Int.floor_intCast] at hle
        have hmem := hF_mono hfl_le (hF_mul (hbound d a₁.1 a₁.2 ij.1) (hbound e a₂.1 a₂.2 ij.2))
        refine ⟨hmem, ?_⟩
        by_cases hi : ∃ k₁ : ℤ, (ij.1 : ℚ) * M = k₁
        · rcases hi with ⟨k₁, hk₁⟩
          have hk₂ : (ij.2 : ℚ) * M = ((k - k₁ : ℤ) : ℚ) := by
            push_cast [← hk₁, ← hk, ← hij]; ring
          have hm1 : D ij.1 a₁.1 ∈ F (d + k₁) := by
            have h := hbound d a₁.1 a₁.2 ij.1; rwa [hk₁, ← Int.cast_add, Int.floor_intCast] at h
          have hm2 : D ij.2 a₂.1 ∈ F (e + (k - k₁)) := by
            have h := hbound e a₂.1 a₂.2 ij.2; rwa [hk₂, ← Int.cast_add, Int.floor_intCast] at h
          rw [hDh_gr ij.1 k₁ hk₁ d a₁ hm1, hDh_gr ij.2 (k - k₁) hk₂ e a₂ hm2,
            ← hgr_mul (d + k₁) (e + (k - k₁))]
          exact hgr_congr (by omega) _ _ rfl
        · push Not at hi
          have hstrict : ⌊(d : ℚ) + (ij.1 : ℚ) * M⌋ + ⌊(e : ℚ) + (ij.2 : ℚ) * M⌋ < d + e + k := by
            apply floor_add_floor_lt_of_not_int
            · push_cast [← hk, ← hij]; ring
            · intro m hm
              exact hi (m - d) (by push_cast; linarith)
          have hprev : D ij.1 a₁.1 * D ij.2 a₂.1 ∈ F (d + e + k - 1) :=
            hF_mono (by omega) (hF_mul (hbound d a₁.1 a₁.2 ij.1) (hbound e a₂.1 a₂.2 ij.2))
          rw [(hgr_zero (d + e + k) _).mpr hprev]
          have h0 : Dhfun ij.1 (gr d a₁) = 0 := by
            rw [hDh_hom_eq ij.1 d _ (hgr_hom d a₁)]
            have hni : ¬ ∃ k₁ : ℤ, (ij.1 : ℚ) * M = k₁ := by push Not; exact hi
            simp only [liftDeg, hni, ↓reduceDIte]
          rw [h0, zero_mul]
      have hsum_eq : (⟨D n (a₁.1 * a₂.1), hm12⟩ : F (d + e + k)) =
          ∑ ij ∈ (Finset.antidiagonal n).attach,
            (⟨D ij.1.1 a₁.1 * D ij.1.2 a₂.1, (hterm ij.1 ij.2).1⟩ : F (d + e + k)) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact (D.apply_mul n a₁.1 a₂.1).trans
          (Finset.sum_attach (Finset.antidiagonal n) (fun ij ↦ D ij.1 a₁.1 * D ij.2 a₂.1)).symm
      rw [hsum_eq, map_sum]
      calc ∑ ij ∈ (Finset.antidiagonal n).attach,
              gr (d + e + k) ⟨D ij.1.1 a₁.1 * D ij.1.2 a₂.1, (hterm ij.1 ij.2).1⟩
          = ∑ ij ∈ (Finset.antidiagonal n).attach,
              Dhfun ij.1.1 (gr d a₁) * Dhfun ij.1.2 (gr e a₂) :=
            Finset.sum_congr rfl fun ij _ ↦ (hterm ij.1 ij.2).2
        _ = ∑ ij ∈ Finset.antidiagonal n, Dhfun ij.1 (gr d a₁) * Dhfun ij.2 (gr e a₂) :=
            Finset.sum_attach (Finset.antidiagonal n)
              (fun ij ↦ Dhfun ij.1 (gr d a₁) * Dhfun ij.2 (gr e a₂))
    · have hex_not := hex
      push Not at hex
      rw [hDh_hom_eq n (d + e) _ (hcomp_mul d e _ _ (hgr_hom d a₁) (hgr_hom e a₂))]
      simp only [liftDeg, hex_not, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : ∃ k₁ : ℤ, (ij.1 : ℚ) * M = k₁
      · rcases hi with ⟨k₁, hk₁⟩
        have hj : ¬ ∃ k₂ : ℤ, (ij.2 : ℚ) * M = k₂ := by
          rintro ⟨k₂, hk₂⟩
          exact hex (k₁ + k₂) (by push_cast [← hij, ← hk₁, ← hk₂]; ring)
        have h0 : Dhfun ij.2 (gr e a₂) = 0 := by
          rw [hDh_hom_eq ij.2 e _ (hgr_hom e a₂)]
          simp only [liftDeg, hj, ↓reduceDIte]
        rw [h0, mul_zero]
      · have h0 : Dhfun ij.1 (gr d a₁) = 0 := by
          rw [hDh_hom_eq ij.1 d _ (hgr_hom d a₁)]
          simp only [liftDeg, hi, ↓reduceDIte]
        rw [h0, zero_mul]
  -- Extend Leibniz to arbitrary b₁, b₂ via finite component sums
  have hDh_leibniz : ∀ (n : ℕ) (b₁ b₂ : B),
      Dhfun n (b₁ * b₂) = ∑ ij ∈ Finset.antidiagonal n, Dhfun ij.1 b₁ * Dhfun ij.2 b₂ := by
    intro n b₁ b₂
    obtain ⟨s₁, hs₁⟩ := hcomp_sum b₁
    obtain ⟨s₂, hs₂⟩ := hcomp_sum b₂
    let fL : ℕ → B →ₗ[K] B := fun k ↦
      { toFun := Dhfun k
        map_add' := hDh_add k
        map_smul' := hDh_smul k }
    have h1 : ∀ k, fL k b₁ = ∑ d ∈ s₁, fL k (comp d b₁) := fun k ↦ by
      rw [congr_arg (fL k) hs₁, map_sum]
    have h2 : ∀ k, fL k b₂ = ∑ e ∈ s₂, fL k (comp e b₂) := fun k ↦ by
      rw [congr_arg (fL k) hs₂, map_sum]
    change fL n (b₁ * b₂) = ∑ ij ∈ Finset.antidiagonal n, fL ij.1 b₁ * fL ij.2 b₂
    calc fL n (b₁ * b₂)
        = fL n ((∑ d ∈ s₁, comp d b₁) * (∑ e ∈ s₂, comp e b₂)) :=
          congr_arg (fL n) (congr_arg₂ (· * ·) hs₁ hs₂)
      _ = ∑ d ∈ s₁, ∑ e ∈ s₂, fL n (comp d b₁ * comp e b₂) := by
          rw [Finset.sum_mul]
          simp only [Finset.mul_sum, map_sum]
      _ = ∑ d ∈ s₁, ∑ e ∈ s₂,
            ∑ ij ∈ Finset.antidiagonal n, fL ij.1 (comp d b₁) * fL ij.2 (comp e b₂) :=
          Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦
            hDh_leibniz_hom n d e (comp d b₁) (comp e b₂) (hcomp_idem d b₁) (hcomp_idem e b₂)
      _ = ∑ ij ∈ Finset.antidiagonal n,
            (∑ d ∈ s₁, fL ij.1 (comp d b₁)) * (∑ e ∈ s₂, fL ij.2 (comp e b₂)) := by
          rw [Finset.sum_comm]
          trans ∑ e ∈ s₂, ∑ ij ∈ Finset.antidiagonal n,
              (∑ d ∈ s₁, fL ij.1 (comp d b₁)) * fL ij.2 (comp e b₂)
          · refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [Finset.sum_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ ij ∈ Finset.antidiagonal n, fL ij.1 b₁ * fL ij.2 b₂ :=
          Finset.sum_congr rfl fun ij _ ↦ by rw [← h1 ij.1, ← h2 ij.2]
  have hDh_one_full : ∀ n, Dhfun n (1 : B) = if n = 0 then 1 else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [↓reduceIte]
      have hm : D 0 (1 : A) ∈ F (0 + 0) := by rw [add_zero, hD.1.apply_zero]; exact hF_one
      rw [← hgr_one, hDh_gr 0 0 (by simp) 0 ⟨1, hF_one⟩ hm]
      exact hgr_congr (add_zero 0) _ ⟨1, hF_one⟩ (hD.1.apply_zero 1)
    · simp only [hn0, ↓reduceIte]
      exact hDh_one n (Nat.pos_of_ne_zero hn0)
  -- Package Dh as HigherDerivation K B
  let Dh : HigherDerivation K B :=
    { toFun := fun n ↦
        { toFun := Dhfun n
          map_add' := hDh_add n
          map_smul' := hDh_smul n }
      map_one' := hDh_one_full
      leibniz' := hDh_leibniz }
  -- Verify homogeneity of Dh
  have hDh_hom : IsHomogeneousOfSlope comp Dh M := by
    intro n d b hb
    constructor
    · intro k hk
      obtain ⟨a, rfl⟩ := hgr_surj d b hb
      have hm : D n a.1 ∈ F (d + k) := by
        have h := hbound d a.1 a.2 n; rwa [hk, ← Int.cast_add, Int.floor_intCast] at h
      change comp (d + k) (Dhfun n (gr d a)) = Dhfun n (gr d a)
      rw [hDh_gr n k hk d a hm, hgr_hom]
    · intro hni
      change Dhfun n b = 0
      rw [hDh_hom_eq n d b hb]
      have hni' : ¬ ∃ k : ℤ, (n : ℚ) * M = k := by push Not; exact hni
      simp only [liftDeg, hni', ↓reduceDIte]
  -- Verify IsLFI for Dh
  have hDh_norm : Dh.IsNormalized := by
    ext b
    obtain ⟨s, hs⟩ := hcomp_sum b
    have h0 : ∀ d, Dh 0 (comp d b) = comp d b := fun d ↦ by
      obtain ⟨a, ha⟩ := hgr_surj d (comp d b) (hcomp_idem d b)
      rw [← ha]
      change Dhfun 0 (gr d a) = gr d a
      have hm : D 0 a.1 ∈ F (d + 0) := by rw [add_zero, hD.1.apply_zero]; exact a.2
      rw [hDh_gr 0 0 (by simp) d a hm]
      exact hgr_congr (add_zero d) _ a (hD.1.apply_zero a.1)
    conv_rhs => rw [hs]
    conv_lhs => rw [hs]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ h0 d
  have hDh_lf : Dh.IsLocallyFinite := by
    intro b
    obtain ⟨s, hs⟩ := hcomp_sum b
    have hhom_lf : ∀ d : ℤ, ∃ N : ℕ, ∀ n ≥ N, Dh n (comp d b) = 0 := fun d ↦ by
      obtain ⟨a, ha⟩ := hgr_surj d (comp d b) (hcomp_idem d b)
      obtain ⟨N, hN⟩ := hD.2.1 a.1
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [← ha]
      by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
      · rcases hex with ⟨k, hk⟩
        have hm : D n a.1 ∈ F (d + k) := by rw [hN n hn]; exact (F _).zero_mem
        change Dhfun n (gr d a) = 0
        rw [hDh_gr n k hk d a hm]
        have h0 : (⟨D n a.1, hm⟩ : F (d + k)) = 0 := Subtype.ext (hN n hn)
        rw [h0, map_zero]
      · push Not at hex
        exact (hDh_hom n d (gr d a) (hgr_hom d a)).2 hex
    let N : ℕ := s.sup (fun d ↦ Classical.choose (hhom_lf d))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [hs, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    exact Classical.choose_spec (hhom_lf d) n ((Finset.le_sup hd).trans hn)
  have hDh_iter : Dh.IsIterative := by
    intro i j b
    obtain ⟨s, hs⟩ := hcomp_sum b
    have hhom_iter : ∀ d : ℤ,
        Dh i (Dh j (comp d b)) = (i + j).choose i • Dh (i + j) (comp d b) := by
      intro d
      obtain ⟨a, ha⟩ := hgr_surj d (comp d b) (hcomp_idem d b)
      rw [← ha]
      by_cases hj : ∃ kj : ℤ, (j : ℚ) * M = kj
      · rcases hj with ⟨kj, hkj⟩
        by_cases hi : ∃ ki : ℤ, (i : ℚ) * M = ki
        · rcases hi with ⟨ki, hki⟩
          have hij : ((i + j : ℕ) : ℚ) * M = ((ki + kj : ℤ) : ℚ) := by
            push_cast [← hki, ← hkj]; ring
          have hmj : D j a.1 ∈ F (d + kj) := by
            have h := hbound d a.1 a.2 j; rwa [hkj, ← Int.cast_add, Int.floor_intCast] at h
          have hmij : D i (D j a.1) ∈ F (d + kj + ki) := by
            have h := hbound (d + kj) (D j a.1) hmj i
            rwa [hki, ← Int.cast_add, Int.floor_intCast] at h
          have hmadd : D (i + j) a.1 ∈ F (d + (ki + kj)) := by
            have h := hbound d a.1 a.2 (i + j)
            rwa [hij, ← Int.cast_add, Int.floor_intCast] at h
          change Dhfun i (Dhfun j (gr d a)) = (i + j).choose i • Dhfun (i + j) (gr d a)
          rw [hDh_gr j kj hkj d a hmj, hDh_gr i ki hki (d + kj) ⟨D j a.1, hmj⟩ hmij,
            hDh_gr (i + j) (ki + kj) hij d a hmadd, ← map_nsmul]
          exact hgr_congr (by omega) _ _ (hD.2.2 i j a.1)
        · push Not at hi
          have hlhs : Dh i (Dh j (gr d a)) = 0 :=
            (hDh_hom i (d + kj) (Dh j (gr d a))
              ((hDh_hom j d (gr d a) (hgr_hom d a)).1 kj hkj)).2 hi
          rw [hlhs]
          have hni : ∀ k : ℤ, ((i + j : ℕ) : ℚ) * M ≠ k := fun k hk ↦
            hi (k - kj) (by push_cast at hk ⊢; linarith)
          rw [(hDh_hom (i + j) d (gr d a) (hgr_hom d a)).2 hni, smul_zero]
      · push Not at hj
        have hlhs : Dh i (Dh j (gr d a)) = 0 := by
          rw [(hDh_hom j d (gr d a) (hgr_hom d a)).2 hj, map_zero]
        rw [hlhs]
        by_cases hij : ∃ k : ℤ, ((i + j : ℕ) : ℚ) * M = k
        · rcases hij with ⟨k, hk⟩
          have hmj := hbound d a.1 a.2 j
          have hmij := hbound ⌊(d : ℚ) + (j : ℚ) * M⌋ (D j a.1) hmj i
          have hstrict : ⌊(⌊(d : ℚ) + (j : ℚ) * M⌋ : ℚ) + (i : ℚ) * M⌋ < d + k := by
            apply floor_floor_add_lt_of_not_int
            · push_cast [← hk]; ring
            · intro m hm
              exact hj (m - d) (by push_cast; linarith)
          have hprev : D i (D j a.1) ∈ F (d + k - 1) := hF_mono (by omega) hmij
          have hmadd : D (i + j) a.1 ∈ F (d + k) := by
            have h := hbound d a.1 a.2 (i + j)
            rwa [hk, ← Int.cast_add, Int.floor_intCast] at h
          change 0 = (i + j).choose i • Dhfun (i + j) (gr d a)
          rw [hDh_gr (i + j) k hk d a hmadd, ← map_nsmul]
          symm
          rw [hgr_zero (d + k)]
          change (i + j).choose i • D (i + j) a.1 ∈ F (d + k - 1)
          rwa [← hD.2.2 i j a.1]
        · push Not at hij
          rw [(hDh_hom (i + j) d (gr d a) (hgr_hom d a)).2 hij, smul_zero]
    conv_lhs => rw [hs]
    conv_rhs => rw [hs]
    rw [map_sum, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ hhom_iter d
  have hDh : Dh.IsLFI := ⟨hDh_norm, hDh_lf, hDh_iter⟩
  -- Nontriviality: pick pair (i₀, n₀) attaining M = pairs.sup' slopeOf
  obtain ⟨⟨i₀, n₀⟩, hmem₀, hM_eq⟩ := Finset.exists_mem_eq_sup' hpairs_ne slopeOf
  have hmem₀' := Finset.mem_filter.mp hmem₀
  have hn₀_pos : 1 ≤ n₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem₀'.1).2).1
  have hne₀ : D n₀ (gen i₀) ≠ 0 := hmem₀'.2
  have hn₀M : (n₀ : ℚ) * M = ((degOf (D n₀ (gen i₀)) - w i₀ : ℤ) : ℚ) := by
    dsimp only [M]
    rw [hM_eq]
    dsimp only [slopeOf]
    have hn₀_ne : (n₀ : ℚ) ≠ 0 := by exact_mod_cast (show n₀ ≠ 0 by omega)
    field_simp [hn₀_ne]
  have hDh_nt : Dh.kerSubalgebra hDh.1 ≠ ⊤ := by
    rw [kerSubalgebra_ne_top_iff]
    refine ⟨n₀, hn₀_pos, gr (w i₀) ⟨gen i₀, hgen_mem i₀⟩, ?_⟩
    change Dhfun n₀ (gr (w i₀) ⟨gen i₀, hgen_mem i₀⟩) ≠ 0
    have hm₀ : D n₀ (gen i₀) ∈ F (w i₀ + (degOf (D n₀ (gen i₀)) - w i₀)) := by
      have heq : w i₀ + (degOf (D n₀ (gen i₀)) - w i₀) = degOf (D n₀ (gen i₀)) := by omega
      rw [heq]; exact hdeg_mem _ hne₀
    rw [hDh_gr n₀ (degOf (D n₀ (gen i₀)) - w i₀) hn₀M (w i₀) ⟨gen i₀, hgen_mem i₀⟩ hm₀]
    intro h0
    have hprev := (hgr_zero _ _).mp h0
    have heq : w i₀ + (degOf (D n₀ (gen i₀)) - w i₀) - 1 = degOf (D n₀ (gen i₀)) - 1 := by omega
    rw [heq] at hprev
    exact hdeg_nmem _ hne₀ hprev
  refine ⟨M, Dh, hDh, hDh_nt, hDh_hom, hbound, fun d a n k hk hmem ↦ hDh_gr n k hk d a hmem⟩

end FilteredHomogenization

/-! ### 3. Weighted homogenization on `MvPolynomial σ K` -/

section MvPolynomialWeighted

variable {K σ : Type*} [Field K]

/-- Integer-indexed weighted homogeneous component projection on `MvPolynomial σ K` for a
nonnegative weight function `w : σ → ℕ`, vanishing on negative degrees. -/
noncomputable def mvWeightedComp (w : σ → ℕ) (d : ℤ) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  if 0 ≤ d then MvPolynomial.weightedHomogeneousComponent w d.toNat else 0

/-- Leading weighted homogeneous form of a multivariate polynomial `p` with respect to
`w : σ → ℕ`. -/
noncomputable def mvWeightedLeading (w : σ → ℕ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  MvPolynomial.weightedHomogeneousComponent w (p.weightedTotalDegree w) p

/-- For `0 ≤ d`, `mvWeightedComp w d` is `MvPolynomial.weightedHomogeneousComponent w d.toNat`. -/
theorem mvWeightedComp_of_nonneg (w : σ → ℕ) {d : ℤ} (hd : 0 ≤ d) :
    mvWeightedComp (K := K) w d = MvPolynomial.weightedHomogeneousComponent w d.toNat := by
  simp only [mvWeightedComp, hd, ↓reduceIte]

/-- For `d < 0`, `mvWeightedComp w d = 0`. -/
theorem mvWeightedComp_of_neg (w : σ → ℕ) {d : ℤ} (hd : d < 0) :
    mvWeightedComp (K := K) w d = 0 := by
  have hnot : ¬ (0 ≤ d) := not_le.mpr hd
  simp only [mvWeightedComp, hnot, ↓reduceIte]

/-- `mvWeightedComp w d` is idempotent. -/
theorem mvWeightedComp_idem (w : σ → ℕ) (d : ℤ) (p : MvPolynomial σ K) :
    mvWeightedComp w d (mvWeightedComp w d p) = mvWeightedComp w d p := by
  by_cases hd : 0 ≤ d
  · rw [mvWeightedComp_of_nonneg w hd]
    exact (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d.toNat p
      ).weightedHomogeneousComponent_same
  · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd)]; simp

/-- Distinct weighted component projections are orthogonal. -/
theorem mvWeightedComp_orth (w : σ → ℕ) (d e : ℤ) (p : MvPolynomial σ K) (hde : d ≠ e) :
    mvWeightedComp w d (mvWeightedComp w e p) = 0 := by
  by_cases hd : 0 ≤ d
  · by_cases he : 0 ≤ e
    · rw [mvWeightedComp_of_nonneg w hd, mvWeightedComp_of_nonneg w he]
      refine (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous e.toNat p
        ).weightedHomogeneousComponent_ne d.toNat ?_
      intro hEq
      exact hde (by omega)
    · rw [mvWeightedComp_of_neg w (lt_of_not_ge he)]; simp
  · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd)]; simp

/-- Every polynomial is a finite sum of its `mvWeightedComp` components. -/
theorem mvWeightedComp_sum (w : σ → ℕ) (p : MvPolynomial σ K) :
    ∃ s : Finset ℤ, p = ∑ d ∈ s, mvWeightedComp w d p := by
  classical
  refine ⟨p.support.image (fun m ↦ (Finsupp.weight w m : ℤ)), ?_⟩
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.weight w m : ℤ)]
    · rw [mvWeightedComp_of_nonneg w (Int.natCast_nonneg _), Int.toNat_natCast,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      simp
    · intro d _ hne
      by_cases hd : 0 ≤ d
      · rw [mvWeightedComp_of_nonneg w hd, MvPolynomial.coeff_weightedHomogeneousComponent]
        have hne' : Finsupp.weight w m ≠ d.toNat := by omega
        simp [hne']
      · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd)]; simp
    · intro hnot
      exact absurd (Finset.mem_image.mpr ⟨m, hm, rfl⟩) hnot
  · have h0 : p.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hd : 0 ≤ d
    · rw [mvWeightedComp_of_nonneg w hd, MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs <;> simp [h0]
    · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd)]; simp

/-- The degree-0 component of `1` is `1`. -/
@[simp]
theorem mvWeightedComp_one (w : σ → ℕ) : mvWeightedComp (K := K) w 0 1 = 1 := by
  rw [mvWeightedComp_of_nonneg w le_rfl]
  exact (MvPolynomial.isWeightedHomogeneous_one (R := K) w).weightedHomogeneousComponent_same

/-- The product of weighted homogeneous polynomials of degrees `d` and `e` has degree `d + e`. -/
theorem mvWeightedComp_mul (w : σ → ℕ) (d e : ℤ) (p q : MvPolynomial σ K)
    (hp : mvWeightedComp w d p = p) (hq : mvWeightedComp w e q = q) :
    mvWeightedComp w (d + e) (p * q) = p * q := by
  by_cases hd : 0 ≤ d
  · by_cases he : 0 ≤ e
    · have hp_h : p.IsWeightedHomogeneous w d.toNat := by
        rw [← hp, mvWeightedComp_of_nonneg w hd]
        exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d.toNat p
      have hq_h : q.IsWeightedHomogeneous w e.toNat := by
        rw [← hq, mvWeightedComp_of_nonneg w he]
        exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous e.toNat q
      have hmul := hp_h.mul hq_h
      have hde : 0 ≤ d + e := by omega
      have hto : (d + e).toNat = d.toNat + e.toNat := by omega
      rw [mvWeightedComp_of_nonneg w hde, hto]
      exact hmul.weightedHomogeneousComponent_same
    · rw [mvWeightedComp_of_neg w (lt_of_not_ge he)] at hq
      have hq0 : q = 0 := hq.symm
      rw [hq0, mul_zero, map_zero]
  · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd)] at hp
    have hp0 : p = 0 := hp.symm
    rw [hp0, zero_mul, map_zero]

/-- The leading weighted homogeneous form of a nonzero polynomial is nonzero. -/
theorem mvWeightedLeading_ne_zero (w : σ → ℕ) {p : MvPolynomial σ K} (hp : p ≠ 0) :
    mvWeightedLeading w p ≠ 0 := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hm_eq⟩ := Finset.exists_mem_eq_sup' hne (fun s ↦ Finsupp.weight w s)
  have hdeg : p.weightedTotalDegree w = Finsupp.weight w m := by
    rw [MvPolynomial.weightedTotalDegree, ← Finset.sup'_eq_sup hne]
    exact hm_eq
  intro h0
  have hc := congr_arg (fun q : MvPolynomial σ K ↦ q.coeff m) h0
  rw [mvWeightedLeading, MvPolynomial.coeff_weightedHomogeneousComponent, hdeg] at hc
  simp only [↓reduceIte] at hc
  exact (MvPolynomial.mem_support_iff.mp hm) (hc.trans (by simp))

/-- The leading weighted homogeneous form is weighted homogeneous of degree
`p.weightedTotalDegree w`. -/
theorem mvWeightedLeading_isWeightedHomogeneous (w : σ → ℕ) (p : MvPolynomial σ K) :
    (mvWeightedLeading w p).IsWeightedHomogeneous w (p.weightedTotalDegree w) :=
  MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ p

/-- **Weighted Homogenization on `MvPolynomial σ K`**: for any finite variable type `σ`,
weight `w : σ → ℕ`, and nontrivial LFI higher `K`-derivation `D` on `MvPolynomial σ K`, there
exist a rational slope `M : ℚ` and a nontrivial homogeneous LFI higher `K`-derivation `Dh` of
slope `M` with respect to `mvWeightedComp w` such that every `p ∈ ker(D)` has its leading weighted
homogeneous form `mvWeightedLeading w p` in `ker(Dh)`. -/
theorem exists_weightedHomogenized_mvPolynomial [Finite σ] (w : σ → ℕ)
    {D : HigherDerivation K (MvPolynomial σ K)} (hD : D.IsLFI) (hnt : D.kerSubalgebra hD.1 ≠ ⊤) :
    ∃ (M : ℚ) (Dh : HigherDerivation K (MvPolynomial σ K)) (hDh : Dh.IsLFI),
      Dh.kerSubalgebra hDh.1 ≠ ⊤ ∧
      IsHomogeneousOfSlope (mvWeightedComp w) Dh M ∧
      ∀ p ∈ D.kerSubalgebra hD.1, mvWeightedLeading w p ∈ Dh.kerSubalgebra hDh.1 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  let F : ℤ → Submodule K (MvPolynomial σ K) := fun d ↦
    { carrier := { p | ∀ m ∈ p.support, (Finsupp.weight w m : ℤ) ≤ d }
      add_mem' := fun {p q} hp hq m hm ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
        · exact hp m h1
        · exact hq m h2
      zero_mem' := fun m hm ↦ by simp at hm
      smul_mem' := fun c {p} hp m hm ↦ hp m (MvPolynomial.support_smul hm) }
  have hF_mono : ∀ ⦃d e : ℤ⦄, d ≤ e → F d ≤ F e := fun _ _ hle _ hp m hm ↦ (hp m hm).trans hle
  have hF_one : (1 : MvPolynomial σ K) ∈ F 0 := fun m hm ↦ by
    have hm0 : m = 0 := by
      have h := MvPolynomial.mem_support_iff.mp hm
      by_contra hne
      exact h (by rw [MvPolynomial.coeff_one]; simp [Ne.symm hne])
    subst hm0; simp
  have hF_mul : ∀ ⦃d e : ℤ⦄ ⦃p q : MvPolynomial σ K⦄, p ∈ F d → q ∈ F e → p * q ∈ F (d + e) := by
    intro d e p q hp hq m hm
    have hcoeff : (p * q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have ha : ab.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hb : ab.2 ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hm_eq : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    have hw : (Finsupp.weight w m : ℤ) =
        (Finsupp.weight w ab.1 : ℤ) + (Finsupp.weight w ab.2 : ℤ) := by
      rw [← hm_eq, map_add]; push_cast; rfl
    rw [hw]
    exact add_le_add (hp _ ha) (hq _ hb)
  have hF_cover : ∀ p : MvPolynomial σ K, ∃ d : ℤ, p ∈ F d := fun p ↦
    ⟨Int.ofNat (p.weightedTotalDegree w), fun m hm ↦
      Int.ofNat_le.mpr (MvPolynomial.le_weightedTotalDegree w hm)⟩
  have hF_sep : ∀ p : MvPolynomial σ K, p ≠ 0 → ∃ d : ℤ, p ∉ F d := fun p hp ↦ by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
    refine ⟨-1, fun hmem ↦ ?_⟩
    have := hmem m hm
    omega
  let gr : ∀ d : ℤ, F d →ₗ[K] MvPolynomial σ K := fun d ↦
    (mvWeightedComp (K := K) w d).comp (F d).subtype
  have hgr_hom : ∀ d (a : F d), mvWeightedComp w d (gr d a) = gr d a := fun d a ↦
    mvWeightedComp_idem w d a.1
  have hgr_zero : ∀ d (a : F d), gr d a = 0 ↔ a.1 ∈ F (d - 1) := by
    intro d a
    constructor
    · intro h0 m hm
      have hle : (Finsupp.weight w m : ℤ) ≤ d := a.2 m hm
      by_contra hgt
      have heq : (Finsupp.weight w m : ℤ) = d := by omega
      have hd0 : 0 ≤ d := by omega
      have hc := congr_arg (fun q : MvPolynomial σ K ↦ q.coeff m) h0
      change (mvWeightedComp w d a.1).coeff m = 0 at hc
      rw [mvWeightedComp_of_nonneg w hd0, MvPolynomial.coeff_weightedHomogeneousComponent] at hc
      have hnat : Finsupp.weight w m = d.toNat := by omega
      simp only [hnat, ↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hm) hc
    · intro hprev
      by_cases hd0 : 0 ≤ d
      · ext m
        change (mvWeightedComp w d a.1).coeff m = 0
        rw [mvWeightedComp_of_nonneg w hd0, MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hw
        · by_contra hne
          have := hprev m (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
      · change mvWeightedComp w d a.1 = 0
        rw [mvWeightedComp_of_neg w (lt_of_not_ge hd0)]; rfl
  have hgr_surj : ∀ d (b : MvPolynomial σ K), mvWeightedComp w d b = b → ∃ a : F d, gr d a = b := by
    intro d b hb
    have hmem : b ∈ F d := by
      intro m hm
      by_cases hd0 : 0 ≤ d
      · have hhom : b.IsWeightedHomogeneous w d.toNat := by
          rw [← hb, mvWeightedComp_of_nonneg w hd0]
          exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d.toNat b
        have heq := hhom (MvPolynomial.mem_support_iff.mp hm)
        omega
      · rw [mvWeightedComp_of_neg w (lt_of_not_ge hd0)] at hb
        have hb0 : b = 0 := hb.symm
        rw [hb0] at hm; simp at hm
    exact ⟨⟨b, hmem⟩, hb⟩
  have hgr_mul : ∀ d e (a : F d) (b : F e),
      gr (d + e) ⟨a.1 * b.1, hF_mul a.2 b.2⟩ = gr d a * gr e b := by
    intro d e a b
    by_cases hd : 0 ≤ d
    · by_cases he : 0 ≤ e
      · ext m
        change (mvWeightedComp w (d + e) (a.1 * b.1)).coeff m =
          (mvWeightedComp w d a.1 * mvWeightedComp w e b.1).coeff m
        rw [mvWeightedComp_of_nonneg w (by omega : 0 ≤ d + e), mvWeightedComp_of_nonneg w hd,
          mvWeightedComp_of_nonneg w he, MvPolynomial.coeff_weightedHomogeneousComponent,
          MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        split_ifs with hwm
        · refine Finset.sum_congr rfl fun xy hxy ↦ ?_
          have hadd : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
          rw [MvPolynomial.coeff_weightedHomogeneousComponent,
            MvPolynomial.coeff_weightedHomogeneousComponent]
          by_cases hx : a.1.coeff xy.1 = 0
          · simp [hx]
          · by_cases hy : b.1.coeff xy.2 = 0
            · simp [hy]
            · have hwx : (Finsupp.weight w xy.1 : ℤ) ≤ d :=
                a.2 _ (MvPolynomial.mem_support_iff.mpr hx)
              have hwy : (Finsupp.weight w xy.2 : ℤ) ≤ e :=
                b.2 _ (MvPolynomial.mem_support_iff.mpr hy)
              have hwadd : Finsupp.weight w xy.1 + Finsupp.weight w xy.2 = Finsupp.weight w m := by
                rw [← map_add, hadd]
              have h1 : Finsupp.weight w xy.1 = d.toNat := by omega
              have h2 : Finsupp.weight w xy.2 = e.toNat := by omega
              simp [h1, h2]
        · symm
          refine Finset.sum_eq_zero fun xy hxy ↦ ?_
          have hadd : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
          rw [MvPolynomial.coeff_weightedHomogeneousComponent,
            MvPolynomial.coeff_weightedHomogeneousComponent]
          split_ifs with h1 h2
          · exfalso
            have hwadd : Finsupp.weight w m = d.toNat + e.toNat := by
              rw [← hadd, map_add, h1, h2]
            exact hwm (by omega)
          · simp
          · simp
          · simp
      · have hb0 : b.1 = 0 := by
          ext m; by_contra hne
          have := b.2 m (MvPolynomial.mem_support_iff.mpr hne); omega
        change mvWeightedComp w (d + e) (a.1 * b.1) =
          mvWeightedComp w d a.1 * mvWeightedComp w e b.1
        simp [hb0]
    · have ha0 : a.1 = 0 := by
        ext m; by_contra hne
        have := a.2 m (MvPolynomial.mem_support_iff.mpr hne); omega
      change mvWeightedComp w (d + e) (a.1 * b.1) = mvWeightedComp w d a.1 * mvWeightedComp w e b.1
      simp [ha0]
  have hgr_one : gr 0 ⟨1, hF_one⟩ = 1 := mvWeightedComp_one w
  have hgen_mem : ∀ i : σ, (MvPolynomial.X i : MvPolynomial σ K) ∈ F (w i : ℤ) := by
    intro i m hm
    have hm_eq : m = Finsupp.single i 1 := by
      have h := MvPolynomial.mem_support_iff.mp hm
      by_contra hne
      exact h (by rw [MvPolynomial.coeff_X]; simp [Ne.symm hne])
    subst hm_eq
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  have hF_span : ∀ d (p : MvPolynomial σ K), p ∈ F d →
      p ∈ Submodule.span K { x : MvPolynomial σ K | ∃ m : σ →₀ ℕ,
        (∑ i ∈ m.support, (m i : ℤ) * (w i : ℤ)) ≤ d ∧
        x = ∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial σ K) ^ m i } := by
    intro d p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hmono : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • ∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial σ K) ^ m i := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_mul', Finsupp.prod]
    rw [hmono]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
    have hle := hp m hm
    have hsum : (∑ i ∈ m.support, (m i : ℤ) * (w i : ℤ)) = (Finsupp.weight w m : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_eq_mul]
    rw [hsum]
    exact hle
  obtain ⟨M, Dh, hDh, hDh_nt, hDh_hom, hbound, hDh_gr⟩ :=
    exists_homogenized_LFI F hF_mono hF_one hF_mul hF_cover hF_sep
      (mvWeightedComp w) (mvWeightedComp_idem w) (fun d e b h ↦ mvWeightedComp_orth w d e b h)
      (mvWeightedComp_sum w) (mvWeightedComp_mul w) (mvWeightedComp_one w)
      gr hgr_hom hgr_zero hgr_surj hgr_mul hgr_one
      MvPolynomial.X (fun i ↦ (w i : ℤ)) hgen_mem hF_span hD hnt
  refine ⟨M, Dh, hDh, hDh_nt, hDh_hom, fun p hp ↦ ?_⟩
  rw [mem_kerSubalgebra_iff] at hp ⊢
  intro n hn
  let d : ℤ := Int.ofNat (p.weightedTotalDegree w)
  have hp_mem : p ∈ F d := fun m hm ↦ Int.ofNat_le.mpr (MvPolynomial.le_weightedTotalDegree w hm)
  have hlead_eq : mvWeightedLeading w p = gr d ⟨p, hp_mem⟩ := by
    change MvPolynomial.weightedHomogeneousComponent w (p.weightedTotalDegree w) p =
      mvWeightedComp w d p
    have hd0 : 0 ≤ d := Int.natCast_nonneg _
    rw [mvWeightedComp_of_nonneg w hd0]
    rfl
  rw [hlead_eq]
  by_cases hex : ∃ k : ℤ, (n : ℚ) * M = k
  · rcases hex with ⟨k, hk⟩
    have hDn0 : D n p = 0 := hp n hn
    have hmem : D n p ∈ F (d + k) := by rw [hDn0]; exact (F _).zero_mem
    rw [hDh_gr d ⟨p, hp_mem⟩ n k hk hmem]
    have h0 : (⟨D n p, hmem⟩ : F (d + k)) = 0 := Subtype.ext hDn0
    rw [h0, map_zero]
  · push Not at hex
    exact (hDh_hom n d (gr d ⟨p, hp_mem⟩) (hgr_hom d ⟨p, hp_mem⟩)).2 hex

end MvPolynomialWeighted

end HigherDerivation
end Algebra
