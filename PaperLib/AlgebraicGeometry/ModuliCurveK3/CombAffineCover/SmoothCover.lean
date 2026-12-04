module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeChart.Gluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeChart.LocalRegSeq
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeChart.Spreading

/-!
# Smooth Principal Opens and Regular-Sequence Affine Covers of Rational Combs

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`) over a field `k`, this
module constructs the localization transfer map `locAwayLiftOfDvd` along divisibility of
denominators, proves partition-of-unity lifting on finite affine covers, and defines the finite
principal open covers `coverElem0` of `U₀ = {X₀ ≠ 0}` and `coverElem1` of `U₁ = {Xᵣ ≠ 0}`
combining smooth component opens `smoothOpenElem` with the node charts `sNode0` / `sNode1`.

On every open `D(coverElem0 u)` (resp. `D(coverElem1 u)`), the localized comb ideal is generated
by an explicit regular sequence `coverGen0 hr C u` (resp. `coverGen1 hr C u`) of length `r - 1`,
and every non-node point of `C` admits a smooth open denominator nonvanishing at that point.

## Main declarations

* `AlgebraicGeometry.locAwayLiftOfDvd`, `AlgebraicGeometry.locAwayLiftOfDvd_algebraMap`,
  `AlgebraicGeometry.map_ideal_locAwayLiftOfDvd`, `AlgebraicGeometry.isRegSeq_locAwayLiftOfDvd`:
  canonical localization homomorphism `Localization.Away s →+* Localization.Away t` for `s ∣ t`
  and its preservation of extended ideals and regular sequences.
* `AlgebraicGeometry.ideal_sup_span_pow_eq_top`, `AlgebraicGeometry.exists_partition_of_unity`,
  `AlgebraicGeometry.exists_global_lift_of_local_cover`: power invariance, partition of unity
  modulo an ideal, and global lifting from localizations on a finite affine cover.
* `AlgebraicGeometry.SmoothOpenIdx`, `AlgebraicGeometry.smoothOpenElem`,
  `AlgebraicGeometry.smoothOpenElem_lin_dvd`,
  `AlgebraicGeometry.smoothOpenElem_other_compIdeal_eq_top`,
  `AlgebraicGeometry.smoothOpenGen`, `AlgebraicGeometry.isRegSeq_smoothOpenGen`,
  `AlgebraicGeometry.map_combIdeal_smoothOpenElem`: smooth principal opens cutting out a single
  component of `C` together with their local regular-sequence generators.
* `AlgebraicGeometry.CoverIdx`, `AlgebraicGeometry.coverElem0`, `AlgebraicGeometry.coverElem1`,
  `AlgebraicGeometry.coverGen0`, `AlgebraicGeometry.coverGen1`,
  `AlgebraicGeometry.isRegSeq_coverGen0`, `AlgebraicGeometry.isRegSeq_coverGen1`,
  `AlgebraicGeometry.map_combIdeal0_coverElem0`, `AlgebraicGeometry.map_combIdeal1_coverElem1`:
  combined smooth-plus-node finite affine covers of `U₀` and `U₁` and their regular-sequence
  generators.
* `AlgebraicGeometry.exists_smoothOpenElem_ne_zero_of_not_node`: nonvanishing of some smooth open
  denominator at every non-node point of a rational comb component.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section CoverAlgebraHelpers

/-- Canonical localization homomorphism `Localization.Away s →+* Localization.Away t` when
`s ∣ t`. -/
noncomputable def locAwayLiftOfDvd {A : Type*} [CommRing A] {s t : A} (hdvd : s ∣ t) :
    Localization.Away s →+* Localization.Away t :=
  IsLocalization.Away.lift (g := algebraMap A (Localization.Away t)) s (by
    obtain ⟨q, rfl⟩ := hdvd
    exact isUnit_of_mul_isUnit_left
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * q)))

/-- The localization transfer map `locAwayLiftOfDvd hdvd` commutes with `algebraMap`. -/
@[simp]
theorem locAwayLiftOfDvd_algebraMap {A : Type*} [CommRing A] {s t : A} (hdvd : s ∣ t) (x : A) :
    locAwayLiftOfDvd hdvd (algebraMap A (Localization.Away s) x) =
      algebraMap A (Localization.Away t) x :=
  IsLocalization.Away.lift_eq s _ x

/-- Pushing an extended ideal from `Localization.Away s` along `locAwayLiftOfDvd hdvd` recovers
its extension to `Localization.Away t`. -/
theorem map_ideal_locAwayLiftOfDvd {A : Type*} [CommRing A] {s t : A} (hdvd : s ∣ t)
    (I : Ideal A) :
    Ideal.map (locAwayLiftOfDvd hdvd) (Ideal.map (algebraMap A (Localization.Away s)) I) =
      Ideal.map (algebraMap A (Localization.Away t)) I := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    change locAwayLiftOfDvd hdvd (algebraMap A (Localization.Away s) x) ∈
      Ideal.map (algebraMap A (Localization.Away t)) I
    rw [locAwayLiftOfDvd_algebraMap]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change algebraMap A (Localization.Away t) x ∈
      Ideal.map (locAwayLiftOfDvd hdvd) (Ideal.map (algebraMap A (Localization.Away s)) I)
    rw [← locAwayLiftOfDvd_algebraMap hdvd x]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)

/-- The canonical localization map `locAwayLiftOfDvd hdvd` preserves regular sequences. -/
theorem isRegSeq_locAwayLiftOfDvd {A : Type*} [CommRing A] {m : ℕ} {s t : A} (hdvd : s ∣ t)
    {h : Fin m → Localization.Away s} (hreg : IsRegSeq h) :
    IsRegSeq (locAwayLiftOfDvd hdvd ∘ h) := by
  obtain ⟨q, rfl⟩ := hdvd
  let B := Localization.Away s
  let qB : B := algebraMap A B q
  let C := Localization.Away qB
  let D := Localization.Away (s * q)
  have hunit_s : IsUnit (algebraMap A D s) :=
    isUnit_of_mul_isUnit_left
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * q))
  have hunit_q : IsUnit (algebraMap A D q) :=
    isUnit_of_mul_isUnit_right
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * q))
  let φ : B →+* D := locAwayLiftOfDvd ⟨q, rfl⟩
  have hφq : IsUnit (φ qB) := by
    change IsUnit (φ (algebraMap A B q))
    rw [locAwayLiftOfDvd_algebraMap]
    exact hunit_q
  let fwd : C →+* D := IsLocalization.Away.lift qB hφq
  let ψBase : A →+* C := (algebraMap B C).comp (algebraMap A B)
  have hunit_sq : IsUnit (ψBase (s * q)) := by
    rw [map_mul]
    exact ((IsLocalization.Away.algebraMap_isUnit s).map (algebraMap B C)).mul
      (IsLocalization.Away.algebraMap_isUnit qB)
  let bwd : D →+* C := IsLocalization.Away.lift (s * q) hunit_sq
  have hfwd_B : ∀ b : B, fwd (algebraMap B C b) = φ b := fun b ↦
    IsLocalization.Away.lift_eq qB hφq b
  have hfwd_A : ∀ x : A, fwd (algebraMap B C (algebraMap A B x)) = algebraMap A D x := fun x ↦ by
    rw [hfwd_B, locAwayLiftOfDvd_algebraMap]
  have hbwd_A : ∀ x : A, bwd (algebraMap A D x) = algebraMap B C (algebraMap A B x) := fun x ↦
    IsLocalization.Away.lift_eq (s * q) hunit_sq x
  have hleft : bwd.comp fwd = RingHom.id C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers qB)
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hfwd_A, hbwd_A]
  have hright : fwd.comp bwd = RingHom.id D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (s * q))
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hbwd_A, hfwd_A]
  let e : C ≃+* D := RingEquiv.ofRingHom fwd bwd hright hleft
  have hreg' : IsRegSeq (e ∘ algebraMap B C ∘ h) :=
    (hreg.localization (Submonoid.powers qB) (B := C)).of_equiv e
  convert hreg' using 1
  funext j
  exact (hfwd_B (h j)).symm

private theorem isRegSeq_finCast {A : Type*} [CommRing A] {m n : ℕ} (hmn : m = n)
    {h : Fin m → A} (hh : IsRegSeq h) :
    IsRegSeq (fun i : Fin n ↦ h (Fin.cast hmn.symm i)) := by
  subst hmn; simpa using hh

/-- Raising the generators of an affine cover of `Spec(A / I)` to arbitrary powers still yields an
affine cover. -/
theorem ideal_sup_span_pow_eq_top {A : Type*} [CommRing A] {ι : Type*}
    (I : Ideal A) (s : ι → A) (hcov : I ⊔ Ideal.span (Set.range s) = ⊤) (N : ι → ℕ) :
    I ⊔ Ideal.span (Set.range fun u ↦ s u ^ N u) = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPprime := hPmax.isPrime
  have hI : I ≤ P := le_sup_left.trans hle
  have hs : ∀ u, s u ∈ P := fun u ↦
    hPprime.mem_of_pow_mem (N u)
      ((le_sup_right.trans hle) (Ideal.subset_span ⟨u, rfl⟩))
  have htop : (⊤ : Ideal A) ≤ P := by
    rw [← hcov]
    refine sup_le hI (Ideal.span_le.mpr ?_)
    rintro _ ⟨u, rfl⟩; exact hs u
  exact hPmax.ne_top (top_le_iff.mp htop)

/-- Partition of unity modulo `I` for arbitrary powers of the cover elements `s`. -/
theorem exists_partition_of_unity {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    (I : Ideal A) (s : ι → A) (hcov : I ⊔ Ideal.span (Set.range s) = ⊤) (N : ι → ℕ) :
    ∃ (c : A) (r : ι → A), c ∈ I ∧ c + ∑ u : ι, r u * s u ^ N u = 1 := by
  have h1 : (1 : A) ∈ I ⊔ Ideal.span (Set.range fun u ↦ s u ^ N u) := by
    rw [ideal_sup_span_pow_eq_top I s hcov N]; trivial
  rw [Submodule.mem_sup] at h1
  obtain ⟨c, hc, y, hy, hcy⟩ := h1
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨r, hr⟩ := hy
  refine ⟨c, fun u ↦ r u, hc, ?_⟩
  rw [← hcy, ← hr, Finsupp.sum_fintype r (fun i a ↦ a • s i ^ N i) (fun _ ↦ zero_smul _ _)]
  simp only [smul_eq_mul]

/-- Given a finite family of ideals `I : ι → Ideal A` and a finite affine cover `s : κ → A` of
`Spec(A / ⨅ α, I α)`, elements `f : ι → A` that admit a simultaneous lift on every localization
`Localization.Away (s u)` glue to a global element `F : A` with `F - f α ∈ I α` for all `α`. -/
theorem exists_global_lift_of_local_cover {A : Type*} [CommRing A]
    {ι κ : Type*} [Finite ι] [Finite κ]
    (I : ι → Ideal A) (s : κ → A)
    (hcov : (⨅ α, I α) ⊔ Ideal.span (Set.range s) = ⊤) (f : ι → A)
    (hloc : ∀ u : κ, ∃ h : Localization.Away (s u),
      ∀ α, h - algebraMap A (Localization.Away (s u)) (f α) ∈
        Ideal.map (algebraMap A (Localization.Away (s u))) (I α)) :
    ∃ F : A, ∀ α, F - f α ∈ I α := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hclear : ∀ u : κ, ∃ (N : ℕ) (H : A), ∀ α, H - s u ^ N * f α ∈ I α := fun u ↦ by
    obtain ⟨h, hh⟩ := hloc u
    obtain ⟨k₀, H₀, hH₀⟩ := IsLocalization.Away.surj (s u) h
    have hcomp : ∀ α, ∃ M : ℕ, s u ^ M * H₀ - s u ^ (M + k₀) * f α ∈ I α := fun α ↦ by
      have hmem := hh α
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (s u))] at hmem
      obtain ⟨⟨⟨y, hy⟩, ⟨_, m, rfl⟩⟩, hmul⟩ := hmem
      have hmul' : (h - algebraMap A (Localization.Away (s u)) (f α)) *
          algebraMap A (Localization.Away (s u)) (s u) ^ m =
            algebraMap A (Localization.Away (s u)) y := by
        simpa [map_pow] using hmul
      have heq : algebraMap A (Localization.Away (s u)) (H₀ * s u ^ m - s u ^ (k₀ + m) * f α) =
          algebraMap A (Localization.Away (s u)) (s u ^ k₀ * y) := by
        simp only [map_sub, map_mul, map_pow, ← hmul', ← hH₀, pow_add]
        ring
      obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers (s u)) (Localization.Away (s u))).mp heq
      dsimp only at hl
      refine ⟨l + m, ?_⟩
      have hrew : s u ^ (l + m) * H₀ - s u ^ (l + m + k₀) * f α =
          s u ^ l * (H₀ * s u ^ m - s u ^ (k₀ + m) * f α) := by
        rw [pow_add, pow_add, pow_add]; ring
      rw [hrew, hl]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hy)
    choose M hM using hcomp
    let Mmax : ℕ := Finset.univ.sup M
    refine ⟨Mmax + k₀, s u ^ Mmax * H₀, fun α ↦ ?_⟩
    have hle : M α ≤ Mmax := Finset.le_sup (Finset.mem_univ α)
    have hrew : s u ^ Mmax * H₀ - s u ^ (Mmax + k₀) * f α =
        s u ^ (Mmax - M α) * (s u ^ M α * H₀ - s u ^ (M α + k₀) * f α) := by
      have hsub : Mmax - M α + M α = Mmax := Nat.sub_add_cancel hle
      have hsub' : Mmax - M α + (M α + k₀) = Mmax + k₀ := by omega
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hsub, hsub']
    rw [hrew]
    exact Ideal.mul_mem_left _ _ (hM α)
  choose N H hH using hclear
  obtain ⟨c, r, hc, hsum⟩ := exists_partition_of_unity (⨅ α, I α) s hcov N
  refine ⟨∑ u : κ, r u * H u, fun α ↦ ?_⟩
  have hsub : (∑ u : κ, r u * H u) - f α =
      (∑ u : κ, r u * (H u - s u ^ N u * f α)) - c * f α := by
    have h1 : f α = (c + ∑ u : κ, r u * s u ^ N u) * f α := by rw [hsum, one_mul]
    conv_lhs => rw [h1]
    rw [add_mul, Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
    ring
  rw [hsub]
  refine Ideal.sub_mem _ (Ideal.sum_mem _ fun u _ ↦ Ideal.mul_mem_left _ _ (hH u α))
    (Ideal.mul_mem_right _ _ ((Submodule.mem_iInf _).mp hc α))

end CoverAlgebraHelpers

section SmoothCovers

open PaperLib.AlgebraicGeometry (compPt affineVeronesePt affineVeronesePt_apply
  eval_homCoord_affineVeronesePt eval_linForm_affineVeronesePt)

variable {k : Type*} [Field k] {r s : ℕ}

/-- Index type for smooth principal open charts: a component `α`, a flag choosing endpoint `0`
(`false`) vs `Fin.last r` (`true`), and a choice of `2 × 2` minor index `(a_β, b_β)` separating
each other component `β`. -/
abbrev SmoothOpenIdx (r s : ℕ) := Fin (s + 1) × Bool × (Fin (s + 1) → Fin r × Fin r)

/-- Principal open denominator cutting out a smooth neighborhood on component `u.1` disjoint from
all other components of `C` in chart `{X_{row0} ≠ 0}`. -/
noncomputable def smoothOpenElem (C : RationalComb k r s) (row0 : Fin (r + 1))
    (u : SmoothOpenIdx r s) : MvPolynomial (Fin r) k :=
  (if u.2.1 then compLin C u.1 row0 (Fin.last r) else compLin C u.1 row0 0) *
    ∏ β ∈ Finset.univ.erase u.1, minor2x2 (C.comp β) row0 (u.2.2 β).1 (u.2.2 β).2

/-- Unified index type for the finite principal open cover of `U₀` (and `U₁`): smooth opens
together with the `s * (r + 2)` node charts. -/
abbrev CoverIdx (r s : ℕ) := SmoothOpenIdx r s ⊕ (Fin s × Fin (r + 2))

/-- Denominator of the `u`-th open chart in the finite affine cover of `U₀`. -/
noncomputable def coverElem0 (hr : 2 ≤ r) (C : RationalComb k r s) :
    CoverIdx r s → MvPolynomial (Fin r) k :=
  Sum.elim (smoothOpenElem C 0) (fun p ↦ sNode0 hr C p.1 p.2)

/-- Denominator of the `u`-th open chart in the finite affine cover of `U₁`. -/
noncomputable def coverElem1 (hr : 2 ≤ r) (C : RationalComb k r s) :
    CoverIdx r s → MvPolynomial (Fin r) k :=
  Sum.elim (smoothOpenElem C (Fin.last r)) (fun p ↦ sNode1 hr C p.1 p.2)

/-- On a smooth open index `Sum.inl u`, `coverElem0` returns `smoothOpenElem C 0 u`. -/
@[simp]
theorem coverElem0_inl (hr : 2 ≤ r) (C : RationalComb k r s) (u : SmoothOpenIdx r s) :
    coverElem0 hr C (Sum.inl u) = smoothOpenElem C 0 u := rfl

/-- On a node index `Sum.inr p`, `coverElem0` returns the node denominator
`sNode0 hr C p.1 p.2`. -/
@[simp]
theorem coverElem0_inr (hr : 2 ≤ r) (C : RationalComb k r s) (p : Fin s × Fin (r + 2)) :
    coverElem0 hr C (Sum.inr p) = sNode0 hr C p.1 p.2 := rfl

/-- On a smooth open index `Sum.inl u`, `coverElem1` returns
`smoothOpenElem C (Fin.last r) u`. -/
@[simp]
theorem coverElem1_inl (hr : 2 ≤ r) (C : RationalComb k r s) (u : SmoothOpenIdx r s) :
    coverElem1 hr C (Sum.inl u) = smoothOpenElem C (Fin.last r) u := rfl

/-- On a node index `Sum.inr p`, `coverElem1` returns the node denominator
`sNode1 hr C p.1 p.2`. -/
@[simp]
theorem coverElem1_inr (hr : 2 ≤ r) (C : RationalComb k r s) (p : Fin s × Fin (r + 2)) :
    coverElem1 hr C (Sum.inr p) = sNode1 hr C p.1 p.2 := rfl

/-- The endpoint linear form selected by `u.2.1` divides `smoothOpenElem C row0 u`. -/
theorem smoothOpenElem_lin_dvd (C : RationalComb k r s) (row0 : Fin (r + 1))
    (u : SmoothOpenIdx r s) :
    (if u.2.1 then compLin C u.1 row0 (Fin.last r) else compLin C u.1 row0 0) ∣
      smoothOpenElem C row0 u :=
  dvd_mul_right _ _

/-- On the smooth open `D(smoothOpenElem C row0 u)`, the defining ideal of every other component
`β ≠ u.1` becomes the unit ideal. -/
theorem smoothOpenElem_other_compIdeal_eq_top (C : RationalComb k r s) (row0 : Fin (r + 1))
    (u : SmoothOpenIdx r s) {β : Fin (s + 1)} (hβ : β ≠ u.1)
    (hrow : compPoly C β row0 ≠ 0) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (smoothOpenElem C row0 u)))
      (RingHom.ker (evChartComp C β row0).toRingHom) = ⊤ := by
  let q := minor2x2 (C.comp β) row0 (u.2.2 β).1 (u.2.2 β).2
  have hmem : q ∈ RingHom.ker (evChartComp C β row0).toRingHom :=
    minor2x2_mem_compIdeal C β row0 hrow (u.2.2 β).1 (u.2.2 β).2
  have hdvd : q ∣ smoothOpenElem C row0 u :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩)) _
  obtain ⟨c, hc⟩ := hdvd
  have hu : IsUnit (algebraMap (MvPolynomial (Fin r) k)
      (Localization.Away (smoothOpenElem C row0 u)) q) :=
    isUnit_of_mul_isUnit_left (by
      rw [← map_mul, ← hc]; exact IsLocalization.Away.algebraMap_isUnit _)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem) hu

/-- Regular-sequence generators of the comb ideal on a smooth principal open `D(smoothOpenElem)`. -/
noncomputable def smoothOpenGen (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (u : SmoothOpenIdx r s) :
    Fin (r - 1) → Localization.Away (smoothOpenElem C row0 u) :=
  match u with
  | (α, false, f) =>
      locAwayLiftOfDvd (smoothOpenElem_lin_dvd C row0 (α, false, f)) ∘
        compLocalGen0 hr C α row0
  | (α, true, f) =>
      locAwayLiftOfDvd (smoothOpenElem_lin_dvd C row0 (α, true, f)) ∘
        compLocalGenLast hr C α row0

/-- The generators `smoothOpenGen hr C row0 u` form a regular sequence of length `r - 1`. -/
theorem isRegSeq_smoothOpenGen (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (u : SmoothOpenIdx r s) :
    IsRegSeq (smoothOpenGen hr C row0 u) := by
  rcases u with ⟨α, b, f⟩
  cases b
  · exact isRegSeq_locAwayLiftOfDvd _ (isRegSeq_compLocalGen0 hr C α row0)
  · exact isRegSeq_locAwayLiftOfDvd _ (isRegSeq_compLocalGenLast hr C α row0)

/-- On every smooth principal open `D(smoothOpenElem C row0 u)`, the comb ideal is generated by
`smoothOpenGen hr C row0 u`. -/
theorem map_combIdeal_smoothOpenElem (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0) (u : SmoothOpenIdx r s) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (smoothOpenElem C row0 u)))
      (⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom) =
      Ideal.span (Set.range (smoothOpenGen hr C row0 u)) := by
  rw [map_iInf_localization_away]
  have hiInf : (⨅ β : Fin (s + 1), Ideal.map (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (smoothOpenElem C row0 u)))
        (RingHom.ker (evChartComp C β row0).toRingHom)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (smoothOpenElem C row0 u)))
        (RingHom.ker (evChartComp C u.1 row0).toRingHom) := by
    apply le_antisymm (iInf_le _ u.1) (le_iInf fun β ↦ ?_)
    by_cases hβ : β = u.1
    · subst hβ; exact le_rfl
    · rw [smoothOpenElem_other_compIdeal_eq_top C row0 u hβ (hrow β)]; exact le_top
  rw [hiInf]
  rcases u with ⟨α, b, f⟩
  cases b
  · dsimp only [smoothOpenGen]
    have hdvd : compLin C α row0 0 ∣ smoothOpenElem C row0 (α, false, f) :=
      smoothOpenElem_lin_dvd C row0 (α, false, f)
    rw [← map_ideal_locAwayLiftOfDvd hdvd,
      ← span_compLocalGen0 hr C α row0 (hrow α), Ideal.map_span, Set.range_comp]
  · dsimp only [smoothOpenGen]
    have hdvd : compLin C α row0 (Fin.last r) ∣ smoothOpenElem C row0 (α, true, f) :=
      smoothOpenElem_lin_dvd C row0 (α, true, f)
    rw [← map_ideal_locAwayLiftOfDvd hdvd,
      ← span_compLocalGenLast hr C α row0 (hrow α), Ideal.map_span, Set.range_comp]

/-- Local regular-sequence generators of `combIdeal0 C` on every open of the cover `coverElem0`. -/
noncomputable def coverGen0 (hr : 2 ≤ r) (C : RationalComb k r s) (u : CoverIdx r s) :
    Fin (r - 1) → Localization.Away (coverElem0 hr C u) :=
  match u with
  | Sum.inl v => smoothOpenGen hr C 0 v
  | Sum.inr p => fun j ↦
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C p.1 p.2))
        (nodeSeq0 hr C p.1 p.2 (Fin.cast (by omega) j))

/-- Local regular-sequence generators of `combIdeal1 C` on every open of the cover `coverElem1`. -/
noncomputable def coverGen1 (hr : 2 ≤ r) (C : RationalComb k r s) (u : CoverIdx r s) :
    Fin (r - 1) → Localization.Away (coverElem1 hr C u) :=
  match u with
  | Sum.inl v => smoothOpenGen hr C (Fin.last r) v
  | Sum.inr p => fun j ↦
      nodeGlueEquiv hr C p.1 p.2
        (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C p.1 p.2))
          (nodeSeq0 hr C p.1 p.2 (Fin.cast (by omega) j)))

/-- On every chart of the cover `coverElem0`, `coverGen0 hr C u` is a regular sequence of length
`r - 1`. -/
theorem isRegSeq_coverGen0 (hr : 2 ≤ r) (C : RationalComb k r s) (u : CoverIdx r s) :
    IsRegSeq (coverGen0 hr C u) := by
  cases u with
  | inl v => exact isRegSeq_smoothOpenGen hr C 0 v
  | inr p => exact isRegSeq_finCast (by omega) (isRegSeq_nodeSeq0 hr C p.1 p.2)

/-- On every chart of the cover `coverElem1`, `coverGen1 hr C u` is a regular sequence of length
`r - 1`. -/
theorem isRegSeq_coverGen1 (hr : 2 ≤ r) (C : RationalComb k r s) (u : CoverIdx r s) :
    IsRegSeq (coverGen1 hr C u) := by
  cases u with
  | inl v => exact isRegSeq_smoothOpenGen hr C (Fin.last r) v
  | inr p => exact isRegSeq_finCast (by omega) (isRegSeq_nodeSeq1 hr C p.1 p.2)

/-- On every chart `D(coverElem0 hr C u)` of `U₀`, `combIdeal0 C` is generated by `coverGen0`. -/
theorem map_combIdeal0_coverElem0 (hr : 2 ≤ r) (C : RationalComb k r s) (u : CoverIdx r s) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem0 hr C u)))
      (combIdeal0 C) = Ideal.span (Set.range (coverGen0 hr C u)) := by
  cases u with
  | inl v =>
      rw [combIdeal0_eq_iInf]
      exact map_combIdeal_smoothOpenElem hr C 0 (fun α ↦ compF_ne_zero C α) v
  | inr p =>
      change Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (sNode0 hr C p.1 p.2))) (combIdeal0 C) =
        Ideal.span (Set.range (coverGen0 hr C (Sum.inr p)))
      rw [map_combIdeal0_sNode0 hr C p.1 p.2]
      refine congrArg Ideal.span (Set.ext fun x ↦ ?_)
      simp only [Set.mem_range, coverGen0, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (by omega) j, by simpa using hj⟩,
        fun ⟨j, hj⟩ ↦ ⟨Fin.cast (by omega) j, hj⟩⟩

/-- On every chart `D(coverElem1 hr C u)` of `U₁`, `combIdeal1 C` is generated by `coverGen1`. -/
theorem map_combIdeal1_coverElem1 (hr : 2 ≤ r) (C : RationalComb k r s) (u : CoverIdx r s) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem1 hr C u)))
      (combIdeal1 C) = Ideal.span (Set.range (coverGen1 hr C u)) := by
  cases u with
  | inl v =>
      rw [combIdeal1_eq_iInf]
      exact map_combIdeal_smoothOpenElem hr C (Fin.last r) (fun α ↦ compG_ne_zero C α) v
  | inr p =>
      change Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (sNode1 hr C p.1 p.2))) (combIdeal1 C) =
        Ideal.span (Set.range (coverGen1 hr C (Sum.inr p)))
      rw [map_combIdeal1_sNode1 hr C p.1 p.2]
      refine congrArg Ideal.span (Set.ext fun x ↦ ?_)
      simp only [Set.mem_range, coverGen1, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (by omega) j, by simpa using hj⟩,
        fun ⟨j, hj⟩ ↦ ⟨Fin.cast (by omega) j, hj⟩⟩

private theorem eval_homCoord_compPt (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (u v : k) (hw : (C.comp α).mulVec (veroneseHom r u v) row0 ≠ 0) :
    (fun l : Fin (r + 1) ↦ MvPolynomial.eval (compPt C α row0 u v) (homCoord r row0 l)) =
      ((C.comp α).mulVec (veroneseHom r u v) row0)⁻¹ •
        (C.comp α).mulVec (veroneseHom r u v) := by
  ext l
  change MvPolynomial.eval (affineVeronesePt (C.comp α) row0 u v) (homCoord r row0 l) = _
  rw [eval_homCoord_affineVeronesePt (C.comp α) row0 u v hw l, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

private theorem compPt_div_scale (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1))
    {u v : k} (hu : u ≠ 0) :
    compPt C α row0 u v = compPt C α row0 1 (v / u) := by
  have hv : veroneseHom r u v = u ^ r • veroneseHom r 1 (v / u) := by
    ext j
    simp only [veroneseHom_apply, Pi.smul_apply, smul_eq_mul, one_pow, one_mul, div_pow]
    rw [show u ^ r = u ^ (r - j.val) * u ^ j.val by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]]
    field_simp [pow_ne_zero j.val hu]
  ext i
  change affineVeronesePt (C.comp α) row0 u v i = affineVeronesePt (C.comp α) row0 1 (v / u) i
  simp only [affineVeronesePt_apply, hv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ (pow_ne_zero r hu)]

private theorem compPt_tooth_eq_spine (C : RationalComb k r s) (row0 : Fin (r + 1))
    (i : Fin s) (m : Fin (r + 2)) :
    compPt C i.succ row0 1 (C.toothPt i m) = compPt C 0 row0 1 (C.spinePt i m) := by
  obtain ⟨hγ, hw⟩ := nodeRatio_spec C i m
  ext j
  change affineVeronesePt (C.comp i.succ) row0 1 (C.toothPt i m) j =
    affineVeronesePt (C.comp 0) row0 1 (C.spinePt i m) j
  simp only [affineVeronesePt_apply, hw, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hγ]

/-- Every non-node point on component `α` in the affine chart `{X_{row0} ≠ 0}` with nonvanishing
selected endpoint coordinate lies in some smooth open `D(smoothOpenElem C row0 (α, b, f))`. -/
theorem exists_smoothOpenElem_ne_zero_of_not_node (hr : 1 ≤ r) (C : RationalComb k r s)
    (α : Fin (s + 1)) (row0 : Fin (r + 1)) (b : Bool) (u v : k)
    (huv : u ≠ 0 ∨ v ≠ 0)
    (hend : (if b then v else u) ≠ 0)
    (hw : (C.comp α).mulVec (veroneseHom r u v) row0 ≠ 0)
    (hnotnode : ∀ (i : Fin s) (m : Fin (r + 2)),
      compPt C α row0 u v ≠ compPt C 0 row0 1 (C.spinePt i m)) :
    ∃ f : Fin (s + 1) → Fin r × Fin r,
      MvPolynomial.eval (compPt C α row0 u v) (smoothOpenElem C row0 (α, b, f)) ≠ 0 := by
  let p := compPt C α row0 u v
  have hsep : ∀ β : Fin (s + 1), β ≠ α →
      ∃ ab : Fin r × Fin r, MvPolynomial.eval p (minor2x2 (C.comp β) row0 ab.1 ab.2) ≠ 0 := by
    intro β hβα
    obtain ⟨a, b', hne⟩ := exists_minor2x2_eval_ne_zero hr (C.comp_det_ne_zero β) row0 p
      (fun u' v' c huv' hc heq ↦ by
        rw [eval_homCoord_compPt C α row0 u v hw, smul_smul] at heq
        have hc' : c * ((C.comp α).mulVec (veroneseHom r u v) row0)⁻¹ ≠ 0 :=
          mul_ne_zero hc (inv_ne_zero hw)
        refine Fin.cases ?_ (fun i ↦ ?_) α hβα heq hc' hnotnode
        · intro hβ0 heq hc' hnot
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hβ0
          obtain ⟨hu, _, m, hsp, _⟩ := C.exact_spine_tooth i u v u' v' huv huv' _ hc' heq
          exact hnot i m ((compPt_div_scale C 0 row0 hu).trans (by rw [hsp]))
        · intro hβi heq hc' hnot
          refine Fin.cases ?_ (fun j ↦ ?_) β hβi heq hc'
          · intro _ heq hc'
            have heq' : (C.comp i.succ).mulVec (veroneseHom r u v) =
                (c * ((C.comp i.succ).mulVec (veroneseHom r u v) row0)⁻¹)⁻¹ •
                  (C.comp 0).mulVec (veroneseHom r u' v') := by
              rw [heq, inv_smul_smul₀ hc']
            obtain ⟨_, hu, m, _, hto⟩ :=
              C.exact_spine_tooth i u' v' u v huv' huv _ (inv_ne_zero hc') heq'
            exact hnot i m ((compPt_div_scale C i.succ row0 hu).trans
              (by rw [hto, compPt_tooth_eq_spine]))
          · intro hji heq hc'
            exact C.teeth_disjoint (fun h ↦ hji (congrArg Fin.succ h)) u' v' u v _ huv' huv hc' heq)
    exact ⟨(a, b'), hne⟩
  classical
  let pick : Fin (s + 1) → Fin r × Fin r := fun β ↦
    if h : β ≠ α then (hsep β h).choose else (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨pick, ?_⟩
  rw [smoothOpenElem, map_mul, map_prod]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun β hβ ↦ ?_)
  · cases b
    · change MvPolynomial.eval (affineVeronesePt (C.comp α) row0 u v)
        (linForm (C.comp α) row0 0) ≠ 0
      rw [eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 u v hw 0]
      simp only [veroneseHom_apply, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
      exact div_ne_zero (pow_ne_zero r hend) hw
    · change MvPolynomial.eval (affineVeronesePt (C.comp α) row0 u v)
        (linForm (C.comp α) row0 (Fin.last r)) ≠ 0
      rw [eval_linForm_affineVeronesePt (C.comp_det_ne_zero α) row0 u v hw (Fin.last r)]
      simp only [veroneseHom_apply, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
      exact div_ne_zero (pow_ne_zero r hend) hw
  · have hβα : β ≠ α := (Finset.mem_erase.mp hβ).1
    change MvPolynomial.eval p (minor2x2 (C.comp β) row0 (pick β).1 (pick β).2) ≠ 0
    have hpick : pick β = (hsep β hβα).choose := by
      dsimp only [pick]; split_ifs; rfl
    rw [hpick]
    exact (hsep β hβα).choose_spec

end SmoothCovers

end AlgebraicGeometry
