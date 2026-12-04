module

public import PaperLib.AlgebraicGeometry.BridgelandStability.AdmissibleHeart
public import PaperLib.AlgebraicGeometry.BridgelandStability.Induced
public import PaperLib.AlgebraicGeometry.Stability.BridgelandStability.GradedVectorSpace
public import PaperLib.CategoryTheory.Abelian.ObjectLength.Basic

/-!
# Finite-Length Harder–Narasimhan Existence and Induced Bridgeland Stability Conditions

This module proves Bridgeland's finite-length Harder–Narasimhan theorem for abelian stability
functions and the induced pre-stability theorem for `F`-admissible hearts, building on the induced
bounded `t`-structure construction in
`PaperLib.AlgebraicGeometry.BridgelandStability.AdmissibleHeart` and the exact-functor pullback
theory in `PaperLib.AlgebraicGeometry.BridgelandStability.Induced`.

## Main declarations

- `CategoryTheory.AbelianStabilityFunction.hasHarderNarasimhan_of_isFiniteLength`:
  Bridgeland's Harder–Narasimhan theorem for every stability function on a finite-length abelian
  category.
- `CategoryTheory.Triangulated.BridgelandPreStability.bijective_triangulatedK0_map_of_admissible`,
  `CategoryTheory.Triangulated.BridgelandPreStability.exists_induced_of_isFunctorAdmissible`:
  bijectivity of `TriangulatedK0.map F` via Quillen dévissage and existence of the induced
  Bridgeland pre-stability condition `σ'` satisfying `F⁻¹ σ' = σ`.
- `CategoryTheory.isFiniteLengthObject_fgRat`,
  `CategoryTheory.hasHarderNarasimhan_of_fgRat`,
  `CategoryTheory.isFiniteLengthObject_boolGradedRat`,
  `CategoryTheory.Triangulated.exists_induced_id_boolGradedDerivedRat`:
  concrete nontrivial witnesses on `FGModuleCat.{0} ℚ`,
  `GradedObject Bool (FGModuleCat.{0} ℚ)`, and
  `DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open TauCeti (AbelianK0 TriangulatedK0)
universe w w' v u v' u'

/-! ### Section 1: Bridgeland's finite-length Harder–Narasimhan theorem -/

namespace AbelianStabilityFunction
section FiniteLengthHN
variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]

omit [EssentiallySmall.{w} A] in
private lemma isZero_of_objectLength_eq_zero {E : A} (h0 : objectLength E = 0) : IsZero E := by
  have hbot : (⊥ : Subobject E) = ⊤ := by
    by_contra hne
    have hge : (1 : WithBot ℕ∞) ≤ Order.krullDim (Subobject E) :=
      le_iSup (fun s : LTSeries (Subobject E) ↦ (s.length : WithBot ℕ∞))
        { length := 1, toFun := ![⊥, ⊤], step := fun ⟨0, _⟩ ↦ lt_of_le_of_ne bot_le hne }
    rw [← coe_objectLength, h0] at hge; exact not_lt_of_ge hge (by decide)
  exact (IsZero.iff_id_eq_zero E).mpr <| by
    have hzero : (⊤ : Subobject E).arrow = 0 := by
      rw [← Subobject.ofLE_arrow hbot.ge, Subobject.bot_arrow, comp_zero]
    rw [← (Subobject.underlyingIso (𝟙 E)).inv_hom_id, Subobject.underlyingIso_top_hom, hzero,
      comp_zero]

omit [EssentiallySmall.{w} A] in
private lemma objectLength_toNat_pos_of_not_isZero {E : A} (hfl : IsFiniteLengthObject E)
    (hE : ¬ IsZero E) : 0 < (objectLength E).toNat := by
  by_contra h0; push Not at h0
  rcases ENat.ne_top_iff_exists.mp ((isFiniteLengthObject_iff_objectLength_ne_top E).mp hfl)
    with ⟨m, hm⟩
  have hm0 : m = 0 := by have : (objectLength E).toNat = m := by rw [← hm]; simp
                         omega
  exact hE (isZero_of_objectLength_eq_zero (by rw [← hm, hm0]; rfl))

private lemma finite_subobject_k0 :
    ∀ (n : ℕ) (E : A), IsFiniteLengthObject E → (objectLength E).toNat ≤ n →
      Set.Finite {x : AbelianK0 A | ∃ U : Subobject E, x = AbelianK0.of (U : A)} := by
  intro n; induction n with
  | zero =>
    intro E hfl hlen
    have hE0 : IsZero E := by
      by_contra hE; exact Nat.not_lt.mpr hlen (objectLength_toNat_pos_of_not_isZero hfl hE)
    refine (Set.finite_singleton (0 : AbelianK0 A)).subset ?_
    rintro _ ⟨U, rfl⟩; exact AbelianK0.of_eq_zero_of_isZero (hE0.of_mono U.arrow)
  | succ n ih =>
    intro E hfl hlen; by_cases hE0 : IsZero E
    · refine (Set.finite_singleton (0 : AbelianK0 A)).subset ?_
      rintro _ ⟨U, rfl⟩; exact AbelianK0.of_eq_zero_of_isZero (hE0.of_mono U.arrow)
    · have _ : IsFiniteLengthObject E := hfl
      have _ : WellFoundedLT (Subobject E) := isArtinianObject.prop_of_is E
      obtain ⟨S, hSne, hSmin⟩ := WellFounded.has_min wellFounded_lt {S : Subobject E | S ≠ ⊥}
        ⟨⊤, fun h ↦ hE0 <| (IsZero.iff_id_eq_zero E).mpr <| by
          rw [← (Subobject.underlyingIso (𝟙 E)).inv_hom_id, Subobject.underlyingIso_top_hom,
            ← Subobject.ofLE_arrow h.le, Subobject.bot_arrow, comp_zero, comp_zero]⟩
      have hS_nz : ¬ IsZero (S : A) := fun hZ ↦ hSne <| by
        rw [← Subobject.mk_arrow S]
        exact (Subobject.mk_eq_bot_iff_zero (f := S.arrow)).mpr (hZ.eq_of_src S.arrow 0)
      let p : E ⟶ cokernel S.arrow := cokernel.π S.arrow
      have hSE : (ShortComplex.mk S.arrow p (cokernel.condition S.arrow)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel S.arrow)
          inferInstance inferInstance
      have hfl_both := hSE.isFiniteLengthObject_X₂_iff.mp hfl
      have hSpos : 0 < (objectLength (S : A)).toNat :=
        objectLength_toNat_pos_of_not_isZero hfl_both.1 hS_nz
      have hQlen : (objectLength (cokernel S.arrow)).toNat ≤ n := by
        have hadd : (objectLength E).toNat =
            (objectLength (S : A)).toNat + (objectLength (cokernel S.arrow)).toNat :=
          hSE.toNat_objectLength_eq_add
        omega
      have hfinQ := ih (cokernel S.arrow) hfl_both.2 hQlen
      refine (hfinQ.union (hfinQ.image (fun x ↦ AbelianK0.of (S : A) + x))).subset ?_
      rintro _ ⟨U, rfl⟩
      let g : (U : A) ⟶ cokernel S.arrow := U.arrow ≫ p
      let V : Subobject (cokernel S.arrow) := imageSubobject g
      have hU_eq : (AbelianK0.of (U : A) : AbelianK0 A) =
          AbelianK0.of (kernel g) + AbelianK0.of (V : A) := by
        rw [AbelianK0.of_eq_of_kernel_add_of_coimage g,
          AbelianK0.of_congr (Abelian.coimageIsoImage g ≪≫ Abelian.imageIsoImage g ≪≫
            (imageSubobjectIso g).symm)]
      let kSub : Subobject E := Subobject.mk (kernel.ι g ≫ U.arrow)
      have hkSub_le_S : kSub ≤ S := by
        obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hSE.fIsKernel (kernel.ι g ≫ U.arrow)
          (by rw [assoc]; exact kernel.condition g)
        exact Subobject.mk_le_of_comm l hl
      by_cases hkbot : kSub = ⊥
      · left; refine ⟨V, ?_⟩
        have hι0 : kernel.ι g = 0 :=
          (cancel_mono U.arrow).mp (by simpa using Subobject.mk_eq_bot_iff_zero.mp hkbot)
        rw [hU_eq, AbelianK0.of_eq_zero_of_isZero (IsZero.of_mono_eq_zero _ hι0), zero_add]
      · right
        have hk_eq_S : kSub = S :=
          (eq_or_lt_of_le hkSub_le_S).resolve_right (hSmin kSub hkbot)
        exact ⟨AbelianK0.of (V : A), ⟨V, rfl⟩, by
          rw [hU_eq, AbelianK0.of_congr ((Subobject.underlyingIso (kernel.ι g ≫ U.arrow)).symm ≪≫
            Subobject.isoOfEq kSub S hk_eq_S)]⟩

private noncomputable def abelianChainSnoc {Z : AbelianStabilityFunction A} {X E Q : A}
    (C : AbelianHarderNarasimhanChain Z X) {u : X ⟶ E} {v : E ⟶ Q} {h0 : u ≫ v = 0}
    (hSES : (ShortComplex.mk u v h0).ShortExact) (hQ : IsZSemistable Z Q)
    (hψ : ∀ i : Fin C.length, (Z.charge (AbelianK0.of Q)).bridgelandPhase <
      (Z.charge (AbelianK0.of (C.grade i))).bridgelandPhase) :
    AbelianHarderNarasimhanChain Z E :=
  let objFn (i : Fin (C.length + 1 + 1)) : A :=
    if hi : i.1 ≤ C.length then C.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E
  let gradeFn (i : Fin (C.length + 1)) : A :=
    if hi : i.1 < C.length then C.grade ⟨i.1, hi⟩ else Q
  have hc_lt {i : Fin (C.length + 1)} (hi : i.1 < C.length) :
      objFn i.castSucc = C.obj (⟨i.1, hi⟩ : Fin C.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (C.length + 1)} (hi : i.1 < C.length) :
      objFn i.succ = C.obj (⟨i.1, hi⟩ : Fin C.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (C.length + 1)} (_ : ¬ i.1 < C.length) :
      objFn i.castSucc = C.obj (Fin.last C.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans (congr_arg C.obj (Fin.ext (by dsimp; omega)))
  have hs_ge {i : Fin (C.length + 1)} (_ : ¬ i.1 < C.length) : objFn i.succ = E :=
    dite_eq_right (by dsimp; omega)
  have hg_lt {i : Fin (C.length + 1)} (hi : i.1 < C.length) : gradeFn i = C.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (C.length + 1)} (hi : ¬ i.1 < C.length) : gradeFn i = Q := dite_eq_right hi
  { length := C.length + 1, obj := objFn, grade := gradeFn,
    isZero_zero := by simpa [objFn] using C.isZero_zero,
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self C.length))),
    mor₁ := fun i ↦ if hi : i.1 < C.length then
        eqToHom (hc_lt hi) ≫ C.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ C.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm,
    mor₂ := fun i ↦ if hi : i.1 < C.length then
        eqToHom (hs_lt hi) ≫ C.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm,
    zero_comp_step := fun i ↦ by
      by_cases hi : i.1 < C.length <;> simp only [hi, ↓reduceDIte, assoc, eqToHom_trans_assoc,
        eqToHom_refl, id_comp]
      · simp [reassoc_of% (C.zero_comp_step ⟨i.1, hi⟩)]
      · simp [reassoc_of% h0],
    shortExact := fun i ↦ by
      by_cases hi : i.1 < C.length
      · refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (eqToIso (hc_lt hi)).symm
          (eqToIso (hs_lt hi)).symm (eqToIso (hg_lt hi)).symm ?_ ?_) (C.shortExact ⟨i.1, hi⟩) <;>
          (dsimp; simp [hi])
      · refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
          ((eqToIso (hc_ge hi) ≪≫ C.isoLast).symm) (eqToIso (hs_ge hi)).symm
          (eqToIso (hg_ge hi)).symm ?_ ?_) hSES <;> (dsimp; simp [hi, assoc]),
    grade_semistable := fun i ↦ by
      dsimp [gradeFn]; split_ifs with hi; exacts [C.grade_semistable ⟨i.1, hi⟩, hQ],
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.1 < C.length
      · simpa [gradeFn, Nat.lt_trans hij hj, hj] using C.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · have hi_lt : i.1 < C.length := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)
        simpa [gradeFn, hi_lt, hj] using hψ ⟨i.1, hi_lt⟩ }

private lemma exists_min_destabilizing_quotient (Z : AbelianStabilityFunction A) {E : A}
    (hfl : IsFiniteLengthObject E) (hE : ¬ IsZero E) :
    ∃ (K Q : A) (ι : K ⟶ E) (π : E ⟶ Q) (h0 : ι ≫ π = 0),
      (ShortComplex.mk ι π h0).ShortExact ∧ IsZSemistable Z Q ∧
        (IsZero K ∨ ∀ ⦃Q' : A⦄ (p : K ⟶ Q') [Epi p], ¬ IsZero Q' →
          (Z.charge (AbelianK0.of Q)).bridgelandPhase <
            (Z.charge (AbelianK0.of Q')).bridgelandPhase) := by
  let _ : IsFiniteLengthObject E := hfl
  have _ : WellFoundedLT (Subobject E) := isArtinianObject.prop_of_is E
  let quotClass (U : Subobject E) : AbelianK0 A := AbelianK0.of E - AbelianK0.of (U : A)
  have hquot_eq : ∀ U : Subobject E, quotClass U = AbelianK0.of (cokernel U.arrow) := fun U ↦ by
    dsimp [quotClass]; rw [AbelianK0.of_eq_add_of_cokernel U.arrow]; abel
  let Pset : Set ℝ := {φ | ∃ U : Subobject E, ¬ IsZero (cokernel U.arrow) ∧
    φ = (Z.charge (quotClass U)).bridgelandPhase}
  have hfin_P : Pset.Finite :=
    ((finite_subobject_k0 (objectLength E).toNat E hfl le_rfl).image
      fun x ↦ (Z.charge (AbelianK0.of E - x)).bridgelandPhase).subset <| by
      rintro _ ⟨U, _, rfl⟩; exact ⟨AbelianK0.of (U : A), ⟨U, rfl⟩, rfl⟩
  have hbot_cok_nz : ¬ IsZero (cokernel (⊥ : Subobject E).arrow) := fun hZ ↦ by
    have : Epi (⊥ : Subobject E).arrow := Preadditive.epi_of_cokernel_zero (hZ.eq_of_tgt _ 0)
    exact hE ((IsZero.iff_id_eq_zero E).mpr ((cancel_epi (⊥ : Subobject E).arrow).mp
      (by simp [Subobject.bot_arrow])))
  obtain ⟨φmin, ⟨U₀, hU₀, hφ₀⟩, hφmin⟩ := hfin_P.exists_minimal ⟨_, ⊥, hbot_cok_nz, rfl⟩
  have hφ_le : ∀ U : Subobject E, ¬ IsZero (cokernel U.arrow) →
      φmin ≤ (Z.charge (AbelianK0.of (cokernel U.arrow))).bridgelandPhase := fun U hU ↦ by
    rw [← hquot_eq]; by_contra hlt; push Not at hlt
    exact not_le_of_gt hlt (hφmin ⟨U, hU, rfl⟩ hlt.le)
  obtain ⟨Ksub, hKmem, hKmin⟩ := WellFounded.has_min wellFounded_lt
    {U : Subobject E | ¬ IsZero (cokernel U.arrow) ∧
      (Z.charge (AbelianK0.of (cokernel U.arrow))).bridgelandPhase = φmin}
    ⟨U₀, hU₀, by rw [← hquot_eq, hφ₀]⟩
  let K : A := (Ksub : A); let Q : A := cokernel Ksub.arrow
  let ι : K ⟶ E := Ksub.arrow; let π : E ⟶ Q := cokernel.π ι
  have hSE : (ShortComplex.mk ι π (cokernel.condition ι)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
  have hEpi_le : ∀ ⦃Q' : A⦄ (p : E ⟶ Q') [Epi p], ¬ IsZero Q' →
      (Z.charge (AbelianK0.of Q)).bridgelandPhase ≤
        (Z.charge (AbelianK0.of Q')).bridgelandPhase := fun {Q'} p _ hQ' ↦ by
    let Up := kernelSubobject p
    have hSE0 : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance
    have hSEp : (ShortComplex.mk Up.arrow p (kernelSubobject_arrow_comp p)).ShortExact :=
      ShortComplex.shortExact_of_iso (ShortComplex.isoMk (kernelSubobjectIso p).symm (Iso.refl E)
        (Iso.refl Q') (by simp [Up]) (by simp)) hSE0
    have eQp : cokernel Up.arrow ≅ Q' :=
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel Up.arrow) hSEp.gIsCokernel
    have hle := hφ_le Up fun hZ ↦ hQ' (hZ.of_iso eQp.symm)
    rwa [← hKmem.2, AbelianK0.of_congr eQp] at hle
  have hQ_ss : IsZSemistable Z Q := isZSemistable_iff_epi.mpr ⟨hKmem.1, fun _ q _ hQ' ↦ by
    have : Epi (π ≫ q) := epi_comp π q; exact hEpi_le (π ≫ q) hQ'⟩
  refine ⟨K, Q, ι, π, cokernel.condition ι, hSE, hQ_ss, ?_⟩
  by_cases hK0 : IsZero K; · exact Or.inl hK0
  refine Or.inr fun Q' p _ hQ' ↦ ?_
  let Nsub : Subobject E := Subobject.mk (kernel.ι p ≫ ι)
  have hNle : Nsub ≤ Ksub := Subobject.mk_le_of_comm (kernel.ι p) rfl
  have hNlt : Nsub < Ksub := lt_of_le_of_ne hNle fun heq ↦ by
    have _ : IsIso (Subobject.ofLE Nsub Ksub hNle) :=
      ⟨Subobject.ofLE Ksub Nsub heq.ge, by simp, by simp⟩
    have hfac : (Subobject.underlyingIso (kernel.ι p ≫ ι)).inv ≫
        Subobject.ofLE Nsub Ksub hNle = kernel.ι p := by
      rw [← cancel_mono ι, assoc, Subobject.ofLE_arrow]; exact Subobject.underlyingIso_arrow _
    have : IsIso (kernel.ι p) := by rw [← hfac]; exact IsIso.comp_isIso
    have hp0 : p = 0 := (cancel_epi (kernel.ι p)).mp (by simp [kernel.condition])
    exact hQ' ((IsZero.iff_id_eq_zero Q').mpr ((cancel_epi p).mp (by simp [hp0])))
  have hK_eq : (AbelianK0.of K : AbelianK0 A) = AbelianK0.of (Nsub : A) + AbelianK0.of Q' := by
    rw [AbelianK0.of_eq_of_kernel_add p,
      AbelianK0.of_congr (Subobject.underlyingIso (kernel.ι p ≫ ι)).symm]
  have hCokN_eq : (AbelianK0.of (cokernel Nsub.arrow) : AbelianK0 A) =
      AbelianK0.of Q' + AbelianK0.of Q := by
    have h1 := AbelianK0.of_eq_add_of_cokernel Nsub.arrow
    have h2 := AbelianK0.of_eq_add_of_cokernel ι
    change AbelianK0.of E = AbelianK0.of K + AbelianK0.of Q at h2; rw [hK_eq] at h2
    exact add_left_cancel (show (AbelianK0.of (Nsub : A) : AbelianK0 A) + _ = _ by
      rw [← h1, h2, add_assoc])
  have hCokN_nz : ¬ IsZero (cokernel Nsub.arrow) := fun hZ ↦ by
    have : Epi Nsub.arrow := Preadditive.epi_of_cokernel_zero (hZ.eq_of_tgt _ 0)
    have : IsIso Nsub.arrow := isIso_of_mono_of_epi Nsub.arrow
    exact not_lt_of_ge le_top ((Subobject.isIso_arrow_iff_eq_top Nsub).mp inferInstance ▸ hNlt)
  have hN_gt : (Z.charge (AbelianK0.of Q)).bridgelandPhase <
      (Z.charge (AbelianK0.of (cokernel Nsub.arrow))).bridgelandPhase := by
    rw [hKmem.2]
    exact lt_of_le_of_ne (hφ_le Nsub hCokN_nz) (fun heq ↦ hKmin Nsub ⟨hCokN_nz, heq.symm⟩ hNlt)
  rw [hCokN_eq, map_add] at hN_gt; by_contra hle; push Not at hle
  linarith [(Complex.bridgelandPhase_add_le_iff
    (Z.charge_mem_upperHalfPlane hQ') (Z.charge_mem_upperHalfPlane hKmem.1)).mpr hle]

/-- **Bridgeland's Finite-Length Harder–Narasimhan Theorem**: every abelian stability function `Z`
on an abelian category `A` whose objects all have finite length satisfies the Harder–Narasimhan
property (`HasHarderNarasimhan Z`). -/
theorem hasHarderNarasimhan_of_isFiniteLength (Z : AbelianStabilityFunction A)
    (hfin : ∀ X : A, isFiniteLengthObject X) : Z.HasHarderNarasimhan := by
  rw [hasHarderNarasimhan_iff]
  suffices ∀ (n : ℕ) (E : A), (objectLength E).toNat ≤ n →
      Nonempty (AbelianHarderNarasimhanChain Z E) from
    fun E ↦ this (objectLength E).toNat E le_rfl
  intro n; induction n with
  | zero =>
    intro E hlen
    exact ⟨AbelianHarderNarasimhanChain.ofIsZero Z (by
      by_contra hE; exact Nat.not_lt.mpr hlen (objectLength_toNat_pos_of_not_isZero (hfin E) hE))⟩
  | succ n ih =>
    intro E hlen; by_cases hE0 : IsZero E
    · exact ⟨AbelianHarderNarasimhanChain.ofIsZero Z hE0⟩
    · obtain ⟨K, Q, ι, π, h0, hSE, hQss, hK_rest⟩ :=
        exists_min_destabilizing_quotient Z (hfin E) hE0
      rcases hK_rest with hK0 | hK_gt
      · have : IsIso π := hSE.isIso_g_iff.mpr hK0
        exact ⟨AbelianHarderNarasimhanChain.single (hQss.of_iso (asIso π).symm)⟩
      · have _ : IsFiniteLengthObject E := hfin E
        have hQpos := objectLength_toNat_pos_of_not_isZero (hfin Q) (isZSemistable_iff.mp hQss).1
        have hKlen : (objectLength K).toNat ≤ n := by
          have hadd : (objectLength E).toNat = (objectLength K).toNat + (objectLength Q).toNat :=
            hSE.toNat_objectLength_eq_add
          omega
        obtain ⟨CK⟩ := ih K hKlen
        refine ⟨abelianChainSnoc CK hSE hQss fun i ↦ ?_⟩
        by_contra hle; push Not at hle
        have hm := CK.chain_length_pos_iff.mpr (fun hZ ↦ CK.chain_length_pos_iff.mp (Fin.pos i) hZ)
        let lastIdx : Fin CK.length := ⟨CK.length - 1, Nat.sub_lt hm zero_lt_one⟩
        have hlast_le : (Z.charge (AbelianK0.of (CK.grade lastIdx))).bridgelandPhase ≤
            (Z.charge (AbelianK0.of (CK.grade i))).bridgelandPhase :=
          CK.phase_strictAnti.antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.2))
        have hsucc : CK.obj (Fin.last CK.length) = CK.obj lastIdx.succ :=
          congr_arg CK.obj (Fin.ext (by dsimp [lastIdx]; omega))
        have _ := (CK.shortExact lastIdx).epi_g
        let pLast : K ⟶ CK.grade lastIdx := CK.isoLast.inv ≫ eqToHom hsucc ≫ CK.mor₂ lastIdx
        have _ : Epi pLast := epi_comp _ _
        linarith [hK_gt pLast (CK.not_isZero_grade lastIdx)]

end FiniteLengthHN
end AbelianStabilityFunction

/-! ### Section 2: Induced Bridgeland pre-stability conditions from `F`-admissible hearts -/

namespace Triangulated
section InducedStability
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [EssentiallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [EssentiallySmall.{w'} D]

namespace BridgelandPreStability
open scoped PaperLib.CategoryTheory.ObjectProperty
open PaperLib.CategoryTheory.ObjectProperty
  (FiniteFiltration hasFiniteFiltration le_hasFiniteFiltration mem_hasFiniteFiltration_iff)

omit [IsTriangulated D] [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] in
private lemma tExact_of_heart_map_le {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (t : TStructure C) [t.IsBounded] (t' : TStructure D) (hh : t.heart.map F ≤ t'.heart) :
    F.TExact t t' := by
  have hstep : ∀ (k : ℕ) (Y : C) (a b : ℤ) [t.IsGE Y a] [t.IsLE Y b],
      (b + 1 - a).toNat ≤ k → (b ≤ 0 → t'.IsLE (F.obj Y) 0) ∧ (0 ≤ a → t'.IsGE (F.obj Y) 0) := by
    intro k; induction k with
    | zero =>
      intro Y a b _ _ hk
      have h0 := F.map_isZero (t.isZero Y b a (by omega))
      exact ⟨fun _ ↦ t'.isLE_of_isZero h0 0, fun _ ↦ t'.isGE_of_isZero h0 0⟩
    | succ k ih =>
      intro Y a b _ _ hk; by_cases hba : b < a
      · have h0 := F.map_isZero (t.isZero Y b a hba)
        exact ⟨fun _ ↦ t'.isLE_of_isZero h0 0, fun _ ↦ t'.isGE_of_isZero h0 0⟩
      · have ih' := @ih ((t.truncLT b).obj Y) a (b - 1) inferInstance
          (t.isLE_truncLT_obj Y b (b - 1) (by lia)) (by omega)
        let H := (t.heartCohomology b).obj ((t.truncGE b).obj Y)
        obtain ⟨hHle, hHge⟩ := (t'.mem_heart_iff _).mp (hh _ ⟨H.obj, H.2, ⟨Iso.refl _⟩⟩)
        have _ : t'.IsLE ((F.obj H.obj)⟦-b⟧) b := t'.isLE_shift (F.obj H.obj) 0 (-b) b (by omega)
        have _ : t'.IsGE ((F.obj H.obj)⟦-b⟧) b := t'.isGE_shift (F.obj H.obj) 0 (-b) b (by omega)
        have etr : F.obj ((t.truncGE b).obj Y) ≅ (F.obj H.obj)⟦-b⟧ :=
          F.mapIso (TStructure.truncGEIsoHeartShift t Y b) ≪≫ (F.commShiftIso (-b)).app H.obj
        have _ : t'.IsLE (F.mapTriangle.obj ((t.triangleLTGE b).obj Y)).obj₃ b :=
          t'.isLE_of_iso etr.symm b
        have _ : t'.IsGE (F.mapTriangle.obj ((t.triangleLTGE b).obj Y)).obj₃ b :=
          t'.isGE_of_iso etr.symm b
        have hΔ := F.map_distinguished _ (t.triangleLTGE_distinguished b Y)
        exact ⟨fun hb0 ↦ t'.isLE₂ _ hΔ 0 (ih'.1 (by omega)) (t'.isLE_of_le _ b 0 hb0),
          fun ha0 ↦ t'.isGE₂ _ hΔ 0 (ih'.2 ha0) (t'.isGE_of_ge _ 0 b (by omega))⟩
  refine { rightTExact := Functor.RightTExact.mk F t t' fun X _ ↦ ?_
           leftTExact := Functor.LeftTExact.mk F t t' fun X _ ↦ ?_ }
  · obtain ⟨a, _, ha, _⟩ := t.exists_isGE_and_isLE X
    exact (@hstep (0 + 1 - a).toNat X a 0 ha _ le_rfl).1 le_rfl
  · obtain ⟨_, b, _, hb⟩ := t.exists_isGE_and_isLE X
    exact (@hstep (b + 1 - 0).toNat X 0 b _ hb le_rfl).2 le_rfl

omit [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] in
private lemma mapHeart_admissible_props {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
    (hInd : F.SatisfiesInd) {t : TStructure C} {t' : TStructure D}
    (ht : t.IsFunctorAdmissible F) (hh : t'.heart = (t.heart.map F).extClosure) [F.TExact t t'] :
    (F.mapHeart t t').Full ∧ (F.mapHeart t t').Faithful ∧
      (∀ Y : t'.heart.FullSubcategory, hasFiniteFiltration (F.mapHeart t t').essImage Y) ∧
      (F.mapHeart t t').essImage.IsClosedUnderSubobjects := by
  let FH := F.mapHeart t t'
  have hfull : FH.Full := ⟨fun {X Y} g ↦ let ⟨f, hf⟩ := ht.full_on_heart X.2 Y.2 g.hom
    ⟨t.heart.homMk f, ObjectProperty.hom_ext _ hf⟩⟩
  have hfaith : FH.Faithful := ⟨fun {X Y} f₁ f₂ heq ↦ sub_eq_zero.mp <| by
    have hFH0 : FH.map (f₁ - f₂) = 0 := by rw [FH.map_sub, heq, sub_self]
    by_contra hne
    have him_nz : ¬ IsZero (Limits.image (f₁ - f₂)) := fun hZ ↦ hne <| by
      rw [← Limits.image.fac (f₁ - f₂), hZ.eq_of_src (Limits.image.ι _) 0, comp_zero]
    have hfac0 : FH.map (Limits.factorThruImage (f₁ - f₂)) ≫
        FH.map (Limits.image.ι (f₁ - f₂)) = 0 := by rw [← FH.map_comp, Limits.image.fac, hFH0]
    have hι0 : FH.map (Limits.image.ι (f₁ - f₂)) = 0 :=
      (cancel_epi (FH.map (Limits.factorThruImage (f₁ - f₂)))).mp (by simpa using hfac0)
    exact him_nz (IsZero.of_full_of_faithful_of_isZero t.heart.ι _
      (hInd.isZero_of_map_isZero (t'.heart.ι.map_isZero
        (IsZero.of_mono_eq_zero (FH.map (Limits.image.ι (f₁ - f₂))) hι0))))⟩
  have hfilt : ∀ Y : t'.heart.FullSubcategory, hasFiniteFiltration FH.essImage Y := fun Y ↦ by
    have hY : ObjectProperty.ExtClosureMem (t.heart.map F) Y.obj := by
      change (t.heart.map F).extClosure Y.obj; rw [← hh]; exact Y.2
    suffices ∀ {Z : D} (_ : ObjectProperty.ExtClosureMem (t.heart.map F) Z) (hZ' : t'.heart Z),
        hasFiniteFiltration FH.essImage ⟨Z, hZ'⟩ from this hY Y.2
    intro Z hZ; induction hZ with
    | @of X hX =>
      intro hX'; rcases hX with ⟨A, hA, ⟨e⟩⟩
      exact le_hasFiniteFiltration _ _ ⟨⟨A, hA⟩, ⟨t'.heart.isoMk e⟩⟩
    | @zero X h0 =>
      intro h0'; exact (mem_hasFiniteFiltration_iff _ _).mpr
        ⟨.zero (IsZero.of_full_of_faithful_of_isZero t'.heart.ι ⟨X, h0'⟩ h0)⟩
    | @iso X₁ X₂ e _ ih =>
      intro h₂'
      obtain ⟨filt⟩ := (mem_hasFiniteFiltration_iff _ _).mp
        (ih (t'.heart.prop_of_iso e.symm h₂'))
      exact (mem_hasFiniteFiltration_iff _ _).mpr ⟨filt.ofIso (t'.heart.isoMk e)⟩
    | @ext T hT h₁ h₃ ih₁ ih₃ =>
      intro h₂'
      have h₁' : t'.heart T.obj₁ := by rw [hh]; exact h₁
      have h₃' : t'.heart T.obj₃ := by rw [hh]; exact h₃
      let S : ShortComplex t'.heart.FullSubcategory :=
        ShortComplex.mk (X₁ := ⟨T.obj₁, h₁'⟩) (X₂ := ⟨T.obj₂, h₂'⟩) (X₃ := ⟨T.obj₃, h₃'⟩)
          (t'.heart.homMk T.mor₁) (t'.heart.homMk T.mor₂)
          (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ T hT))
      exact (hasFiniteFiltration FH.essImage).prop_X₂_of_shortExact
        ((t'.heart_shortExact_iff_exists_distTriang S).mpr ⟨T.mor₃, hT⟩) (ih₁ h₁') (ih₃ h₃')
  exact ⟨hfull, hfaith, hfilt,
    Functor.essImage_isClosedUnderSubobjects_of_hasFiniteFiltration FH hfilt⟩

/-- **Grothendieck Group Isomorphism for `F`-Admissible Hearts**: if `F : C ⥤ D` is triangulated
and satisfies `(Ind)`, `D` is generated by extensions of `F(C)`, and `t` is an `F`-admissible
bounded `t`-structure on `C`, then `TriangulatedK0.map F : TriangulatedK0 C →+ TriangulatedK0 D`
is bijective. -/
theorem bijective_triangulatedK0_map_of_admissible
    {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hInd : F.SatisfiesInd)
    (hgen : (ObjectProperty.ofObj F.obj).extClosure = ⊤)
    {t : TStructure C} (ht : t.IsFunctorAdmissible F) :
    Function.Bijective (TriangulatedK0.map F) := by
  have _ : t.IsBounded := ht.isBounded
  obtain ⟨t', ht'b, hh⟩ := t.exists_induced_of_isFunctorAdmissible ht hgen
  have _ : t'.IsBounded := ht'b
  have _ : F.TExact t t' :=
    tExact_of_heart_map_le t t' (hh ▸ ObjectProperty.le_extClosure (t.heart.map F))
  let FH := F.mapHeart t t'
  obtain ⟨_, _, hfilt_ess, _⟩ := mapHeart_admissible_props hInd ht hh
  have _ : FH.essImage.IsClosedUnderQuotients :=
    Functor.essImage_isClosedUnderQuotients_of_hasFiniteFiltration FH hfilt_ess
  have _ : FH.essImage.ContainsZero := ⟨⟨0, Limits.isZero_zero _, ⟨0, ⟨FH.mapZeroObject⟩⟩⟩⟩
  have _ : FH.essImage.IsClosedUnderBinaryProducts :=
    FH.essImage.isClosedUnderBinaryProducts_of_prop_biprod fun {X Y} ⟨A, ⟨eA⟩⟩ ⟨B, ⟨eB⟩⟩ ↦ by
      have _ := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts FH
      exact ⟨A ⊞ B, ⟨FH.mapBiprod A B ≪≫ biprod.mapIso eA eB⟩⟩
  let FH_lift : t.heart.FullSubcategory ⥤ FH.essImage.FullSubcategory :=
    FH.essImage.lift FH fun X ↦ FH.obj_mem_essImage X
  have _ : FH_lift.Additive :=
    { map_add := fun {_ _} {_ _} ↦ ObjectProperty.hom_ext _ FH.map_add }
  have _ : FH_lift.Full :=
    { map_surjective := fun {_ _} g ↦ let ⟨f, hf⟩ := FH.map_surjective g.hom
        ⟨f, ObjectProperty.hom_ext _ hf⟩ }
  have _ : FH_lift.Faithful :=
    { map_injective := fun {_ _} _ _ h ↦ FH.map_injective (congr_arg (·.hom) h) }
  have _ : FH_lift.EssSurj := { mem_essImage := fun ⟨_, X, ⟨e⟩⟩ ↦ ⟨X, ⟨FH.essImage.isoMk e⟩⟩ }
  have _ : FH_lift.IsEquivalence := {}
  let eEss : t.heart.FullSubcategory ≌ FH.essImage.FullSubcategory := FH_lift.asEquivalence
  have _ : eEss.functor.Additive := inferInstanceAs FH_lift.Additive
  let k0HeartEquiv :=
    (AbelianK0.mapEquiv eEss).trans (PaperLib.AbelianK0.devissageEquiv FH.essImage hfilt_ess)
  have hk0_comm : (TriangulatedK0.map F).comp t.heartK0Equiv.toAddMonoidHom =
      t'.heartK0Equiv.toAddMonoidHom.comp k0HeartEquiv.toAddMonoidHom :=
    AbelianK0.hom_ext fun A ↦ by
      change TriangulatedK0.map F (t.heartK0Equiv (AbelianK0.of A)) =
        t'.heartK0Equiv (PaperLib.AbelianK0.devissageEquiv FH.essImage hfilt_ess
          (AbelianK0.mapEquiv eEss (AbelianK0.of A)))
      rw [t.heartK0Equiv_of, TriangulatedK0.map_of, AbelianK0.mapEquiv_of,
        PaperLib.AbelianK0.devissageEquiv_of, t'.heartK0Equiv_of]; rfl
  have hcomp_eq : (TriangulatedK0.map F : TriangulatedK0 C →+ TriangulatedK0 D) =
      ((t.heartK0Equiv.symm.trans k0HeartEquiv).trans t'.heartK0Equiv).toAddMonoidHom :=
    TriangulatedK0.hom_ext fun X ↦ by
      have hX := DFunLike.congr_fun hk0_comm (t.heartK0Equiv.symm (TriangulatedK0.of X))
      change TriangulatedK0.map F (t.heartK0Equiv (t.heartK0Equiv.symm (TriangulatedK0.of X))) =
        t'.heartK0Equiv (k0HeartEquiv (t.heartK0Equiv.symm (TriangulatedK0.of X))) at hX
      rwa [t.heartK0Equiv.apply_symm_apply] at hX
  rw [hcomp_eq]
  exact ((t.heartK0Equiv.symm.trans k0HeartEquiv).trans t'.heartK0Equiv).bijective

omit [EssentiallySmall.{w} C] [EssentiallySmall.{w'} D] in
private lemma isFiniteLengthObject_heart_of_admissible {F : C ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] (hInd : F.SatisfiesInd) {t : TStructure C} {t' : TStructure D}
    (ht : t.IsFunctorAdmissible F) (hh : t'.heart = (t.heart.map F).extClosure) [F.TExact t t']
    (hfin : ∀ X : t.heart.FullSubcategory, isFiniteLengthObject X) :
    ∀ Y : t'.heart.FullSubcategory, isFiniteLengthObject Y := by
  let FH := F.mapHeart t t'
  obtain ⟨_, _, hfilt_ess, _⟩ := mapHeart_admissible_props hInd ht hh
  intro Y; obtain ⟨filt⟩ := (mem_hasFiniteFiltration_iff _ _).mp (hfilt_ess Y)
  induction filt with
  | zero hZ => exact ⟨isArtinianObject_of_isZero hZ, isNoetherianObject_of_isZero hZ⟩
  | @snoc S hS _ h₃ ih =>
    rcases h₃ with ⟨X, ⟨eX⟩⟩
    have hFH_fl : IsFiniteLengthObject (FH.obj X) := by
      let toSubX (U : Subobject (FH.obj X)) : Subobject X :=
        let hU := FH.essImage.prop_of_mono U.arrow (FH.obj_mem_essImage X)
        have hfU : Mono (FH.preimage (hU.choose_spec.some.hom ≫ U.arrow)) :=
          FH.mono_of_mono_map (by rw [FH.map_preimage]; exact mono_comp _ _)
        @Subobject.mk _ _ _ _ (FH.preimage (hU.choose_spec.some.hom ≫ U.arrow)) hfU
      let emb : Subobject (FH.obj X) ↪o Subobject X :=
        OrderEmbedding.ofMapLEIff toSubX fun U₁ U₂ ↦ by
          let h1 := FH.essImage.prop_of_mono U₁.arrow (FH.obj_mem_essImage X)
          let h2 := FH.essImage.prop_of_mono U₂.arrow (FH.obj_mem_essImage X)
          let f₁ : h1.choose ⟶ X := FH.preimage (h1.choose_spec.some.hom ≫ U₁.arrow)
          let f₂ : h2.choose ⟶ X := FH.preimage (h2.choose_spec.some.hom ≫ U₂.arrow)
          have hf₁ : Mono f₁ := FH.mono_of_mono_map (by rw [FH.map_preimage]; exact mono_comp _ _)
          have hf₂ : Mono f₂ := FH.mono_of_mono_map (by rw [FH.map_preimage]; exact mono_comp _ _)
          refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
          · let g₁₂ := @Subobject.ofMkLEMk _ _ _ _ _ f₁ f₂ hf₁ hf₂ hle
            have hmap := congr_arg FH.map (@Subobject.ofMkLEMk_comp _ _ _ _ _ f₁ f₂ hf₁ hf₂ hle)
            rw [FH.map_comp, FH.map_preimage, FH.map_preimage] at hmap
            exact Subobject.le_of_comm (h1.choose_spec.some.inv ≫ FH.map g₁₂ ≫
              h2.choose_spec.some.hom) (by rw [assoc, assoc, hmap, Iso.inv_hom_id_assoc])
          · refine @Subobject.mk_le_mk_of_comm _ _ _ _ _ f₁ f₂ hf₁ hf₂
              (FH.preimage (h1.choose_spec.some.hom ≫ Subobject.ofLE U₁ U₂ hle ≫
                h2.choose_spec.some.inv)) (FH.map_injective ?_)
            rw [FH.map_comp, FH.map_preimage, FH.map_preimage, FH.map_preimage, assoc, assoc,
              Iso.inv_hom_id_assoc, Subobject.ofLE_arrow]
      have _ : IsFiniteLengthObject X := hfin X
      exact ⟨(isArtinianObject.is_iff _).mpr
          (OrderEmbedding.wellFounded emb (isArtinianObject.prop_of_is X)),
        (isNoetherianObject.is_iff _).mpr
          (OrderEmbedding.wellFounded emb.dual (isNoetherianObject.prop_of_is X))⟩
    exact hS.isFiniteLengthObject_X₂_iff.mpr ⟨ih, isFiniteLengthObject.prop_of_iso eX hFH_fl⟩

open PaperLib.CategoryTheory.Triangulated.BridgelandPreStability
  (heartStabilityFunction heartStabilityFunction_charge_of slice_iff_isZSemistable_of_mem_heart
    ofHeartStability ofHeartStability_slicing ofHeartStability_slicing_tStructure_zero
    ofHeartStability_charge_apply) in
open PaperLib.CategoryTheory.Triangulated.TStructure
  (slicingOfHeartStability slicingOfHeartStability_slice heartStabilitySlice_def) in
/-- **Induced Bridgeland Pre-Stability Theorem**: if `F : C ⥤ D` is triangulated and satisfies
`(Ind)`, `D` is generated by extensions of `F(C)`, the heart `t := σ.slicing.tStructure 0` is
`F`-admissible, and every object of `t.heart` has finite length, then there exists a Bridgeland
pre-stability condition `σ'` on `D` with heart `⟨F(t.heart)⟩` such that `σ' ∈ Dom(F⁻¹)` and
`F⁻¹ σ' = σ`. -/
theorem exists_induced_of_isFunctorAdmissible
    {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated] (hInd : F.SatisfiesInd)
    (hgen : (ObjectProperty.ofObj F.obj).extClosure = ⊤)
    (σ : BridgelandPreStability C) (ht : (σ.slicing.tStructure 0).IsFunctorAdmissible F)
    (hfin : ∀ X : (σ.slicing.tStructure 0).heart.FullSubcategory, isFiniteLengthObject X) :
    ∃ (σ' : BridgelandPreStability D) (hdom : σ'.InPullbackDomain F),
      (σ'.slicing.tStructure 0).heart = ((σ.slicing.tStructure 0).heart.map F).extClosure ∧
        σ'.pullback F hInd hdom = σ := by
  let t := σ.slicing.tStructure 0
  obtain ⟨t', ht'b, hh⟩ := t.exists_induced_of_isFunctorAdmissible ht hgen
  have _ : t'.IsBounded := ht'b
  have _ : F.TExact t t' :=
    tExact_of_heart_map_le t t' (hh ▸ ObjectProperty.le_extClosure (t.heart.map F))
  let FH := F.mapHeart t t'
  obtain ⟨_, _, hfilt_ess, _⟩ := mapHeart_admissible_props hInd ht hh
  let k0Equiv := AddEquiv.ofBijective (TriangulatedK0.map F)
    (bijective_triangulatedK0_map_of_admissible hInd hgen ht)
  let ZD : TriangulatedK0 D →+ ℂ := σ.charge.comp k0Equiv.symm.toAddMonoidHom
  have hZD_map : ∀ X : C, ZD (TriangulatedK0.of (F.obj X)) = σ.charge (TriangulatedK0.of X) :=
    fun X ↦ by
      have h1 : k0Equiv (TriangulatedK0.of X) = TriangulatedK0.of (F.obj X) :=
        TriangulatedK0.map_of F X
      change σ.charge (k0Equiv.symm (TriangulatedK0.of (F.obj X))) = _
      rw [← h1, k0Equiv.symm_apply_apply]
  let Z₀' : AbelianStabilityFunction t'.heart.FullSubcategory :=
    { charge := ZD.comp t'.heartToTriangulatedK0
      charge_mem_upperHalfPlane := fun Y hY ↦ by
        obtain ⟨filt⟩ := (mem_hasFiniteFiltration_iff _ _).mp (hfilt_ess Y)
        have hmem : ∀ {W : t'.heart.FullSubcategory}, FiniteFiltration FH.essImage W → ¬ IsZero W →
            (ZD (t'.heartToTriangulatedK0 (AbelianK0.of W))).MemSemiClosedUpperHalfPlane := by
          intro W filtW; induction filtW with
          | zero hZ => intro hW; exact (hW hZ).elim
          | @snoc S hS _ h₃ ih =>
            intro hW; rcases h₃ with ⟨X, ⟨eX⟩⟩
            have h₃_charge : ZD (t'.heartToTriangulatedK0 (AbelianK0.of S.X₃)) =
                (heartStabilityFunction σ).charge (AbelianK0.of X) := by
              rw [← AbelianK0.of_congr eX, t'.heartToTriangulatedK0_of]
              change ZD (TriangulatedK0.of (F.obj X.obj)) = _
              rw [hZD_map, heartStabilityFunction_charge_of]
            have hsum : ZD (t'.heartToTriangulatedK0 (AbelianK0.of S.X₂)) =
                ZD (t'.heartToTriangulatedK0 (AbelianK0.of S.X₁)) +
                  ZD (t'.heartToTriangulatedK0 (AbelianK0.of S.X₃)) := by
              rw [AbelianK0.of_shortExact hS, map_add, map_add]
            by_cases h₁0 : IsZero S.X₁
            · have h₃_nz : ¬ IsZero X := fun hXZ ↦ hW <| by
                have : IsIso S.g := hS.isIso_g_iff.mpr h₁0
                exact ((FH.map_isZero hXZ).of_iso eX.symm).of_iso (asIso S.g)
              rw [hsum, AbelianK0.of_eq_zero_of_isZero h₁0, map_zero, map_zero, zero_add, h₃_charge]
              exact (heartStabilityFunction σ).charge_mem_upperHalfPlane h₃_nz
            · by_cases h₃0 : IsZero S.X₃
              · rw [hsum, AbelianK0.of_eq_zero_of_isZero h₃0, map_zero, map_zero, add_zero]
                exact ih h₁0
              · rw [hsum, h₃_charge]
                exact (ih h₁0).add ((heartStabilityFunction σ).charge_mem_upperHalfPlane
                  fun hXZ ↦ h₃0 ((FH.map_isZero hXZ).of_iso eX.symm))
        exact hmem filt hY }
  have hHN' : Z₀'.HasHarderNarasimhan :=
    AbelianStabilityFunction.hasHarderNarasimhan_of_isFiniteLength Z₀'
      (isFiniteLengthObject_heart_of_admissible hInd ht hh hfin)
  let σ' := ofHeartStability t' Z₀' hHN'
  have hZ₀'_FH : ∀ X : t.heart.FullSubcategory,
      Z₀'.charge (AbelianK0.of (FH.obj X)) =
        (heartStabilityFunction σ).charge (AbelianK0.of X) :=
    fun X ↦ by
      change ZD (t'.heartToTriangulatedK0 (AbelianK0.of (FH.obj X))) = _
      rw [t'.heartToTriangulatedK0_of]
      change ZD (TriangulatedK0.of (F.obj X.obj)) = _
      rw [hZD_map, heartStabilityFunction_charge_of]
  have hss_imp : ∀ X : t.heart.FullSubcategory,
      IsZSemistable (heartStabilityFunction σ) X → IsZSemistable Z₀' (FH.obj X) := fun X hX ↦ by
    rw [isZSemistable_iff] at hX ⊢
    refine ⟨fun hZ ↦ hX.1 (IsZero.of_full_of_faithful_of_isZero t.heart.ι X
      (hInd.isZero_of_map_isZero (t'.heart.ι.map_isZero hZ))), fun V j _ hV ↦ ?_⟩
    obtain ⟨U, ⟨eU⟩⟩ := FH.essImage.prop_of_mono j (FH.obj_mem_essImage X)
    let i : U ⟶ X := FH.preimage (eU.hom ≫ j)
    have : Mono i := FH.mono_of_mono_map (by rw [FH.map_preimage]; exact mono_comp _ _)
    have hle := hX.2 i fun hZ ↦ hV ((FH.map_isZero hZ).of_iso eU.symm)
    rwa [← hZ₀'_FH U, ← hZ₀'_FH X, AbelianK0.of_congr eU] at hle
  have hslice_imp : ∀ (φ : ℝ) (E : C), σ.slicing.slice φ E → σ'.slicing.pullbackSlice F φ E := by
    intro φ E hEslice; rw [Slicing.pullbackSlice_iff]
    let m : ℤ := 1 - ⌈φ⌉
    have hIoc : φ + (m : ℝ) ∈ Set.Ioc 0 1 := by
      dsimp [m]; push_cast
      exact ⟨by linarith [Int.ceil_lt_add_one φ], by linarith [Int.le_ceil φ]⟩
    rw [← σ'.slicing.slice_shift m φ (F.obj E)]
    refine (σ'.slicing.slice (φ + m)).prop_of_iso ((F.commShiftIso m).app E) ?_
    have hEm_slice := (σ.slicing.slice_shift m φ E).mpr hEslice
    rw [show σ'.slicing = slicingOfHeartStability t' Z₀' hHN' from
      ofHeartStability_slicing t' Z₀' hHN',
      slicingOfHeartStability_slice, heartStabilitySlice_def]
    by_cases hE0 : IsZero (E⟦m⟧); · exact Or.inl (F.map_isZero hE0)
    have hEm_heart : t.heart (E⟦m⟧) := by
      have h := congr_fun (σ.slicing.tStructure_heart 0) (E⟦m⟧); rw [zero_add] at h
      exact h.mpr ⟨σ.slicing.slice_le_sliceIoi hIoc.1 _ hEm_slice,
        σ.slicing.slice_le_sliceIic hIoc.2 _ hEm_slice⟩
    rcases (slice_iff_isZSemistable_of_mem_heart σ hIoc ⟨E⟦m⟧, hEm_heart⟩).mp hEm_slice with
      hZ | ⟨hss, hph⟩
    · exact Or.inl (F.map_isZero (t.heart.ι.map_isZero hZ))
    · have hFn : t'.heart ((F.obj (E⟦m⟧))⟦(0 : ℤ)⟧) :=
        t'.heart.prop_of_iso ((shiftFunctorZero D ℤ).symm.app _) (FH.obj ⟨E⟦m⟧, hEm_heart⟩).2
      have e0 : (⟨(F.obj (E⟦m⟧))⟦(0 : ℤ)⟧, hFn⟩ : t'.heart.FullSubcategory) ≅
          FH.obj ⟨E⟦m⟧, hEm_heart⟩ := t'.heart.isoMk ((shiftFunctorZero D ℤ).app (F.obj (E⟦m⟧)))
      refine Or.inr ⟨0, hFn, by simpa using hIoc, (hss_imp ⟨E⟦m⟧, hEm_heart⟩ hss).of_iso e0.symm,
        ?_⟩
      change (Z₀'.charge (AbelianK0.of ⟨(F.obj (E⟦m⟧))⟦(0 : ℤ)⟧, hFn⟩)).bridgelandPhase = _
      rw [AbelianK0.of_congr e0, hZ₀'_FH, hph]; simp
  have hdom : σ'.InPullbackDomain F := fun E ↦
    let T := (σ.slicing.exists_harderNarasimhan E).some
    ⟨{ T with grade_mem := fun i ↦ hslice_imp (T.phase i) (T.grade i) (T.grade_mem i) }⟩
  refine ⟨σ', hdom, by rw [ofHeartStability_slicing_tStructure_zero, hh], ?_⟩
  refine BridgelandPreStability.ext (TriangulatedK0.hom_ext fun X ↦ ?_)
    (Slicing.ext (funext fun φ ↦ funext fun E ↦ propext ?_))
  · rw [pullback_charge_apply, TriangulatedK0.map_of, ofHeartStability_charge_apply]
    change ZD (t'.heartToTriangulatedK0
      (t'.triangulatedToHeartK0 (TriangulatedK0.of (F.obj X)))) = _
    rw [← t'.heartK0Equiv_toAddMonoidHom, ← t'.heartK0Equiv_symm_toAddMonoidHom]
    exact (congr_arg ZD (t'.heartK0Equiv.apply_symm_apply _)).trans (hZD_map X)
  · rw [pullback_slicing_slice]; refine ⟨fun hpb ↦ ?_, hslice_imp φ E⟩
    by_cases hE0 : IsZero E; · exact (σ.slicing.slice φ).prop_of_isZero hE0
    let T := (σ.slicing.exists_harderNarasimhan E).some
    let Tpb : HarderNarasimhanTower (σ'.slicing.pullbackSlice F) E :=
      { T with grade_mem := fun i ↦ hslice_imp (T.phase i) (T.grade i) (T.grade_mem i) }
    let T1 : HarderNarasimhanTower (σ'.slicing.pullbackSlice F) E :=
      { length := 1, obj := fun i ↦ if i.1 = 0 then 0 else E, grade := fun _ ↦ E
        phase := fun _ ↦ φ, isZero_zero := Limits.isZero_zero C, isoLast := Iso.refl E
        phase_strictAnti := fun _ _ hij ↦ by omega, grade_mem := fun _ ↦ hpb
        not_isZero_grade := fun _ ↦ hE0, mor₁ := fun _ ↦ 0, mor₂ := fun ⟨0, _⟩ ↦ 𝟙 E
        mor₃ := fun _ ↦ 0, distinguished := fun ⟨0, _⟩ ↦ contractible_distinguished₁ E }
    have hlen1 : T.length = 1 := (σ'.pullback F hInd hdom).slicing.tower_length_eq Tpb T1
    have h0lt : 0 < T.length := by omega
    have hph1 : T.phase ⟨0, h0lt⟩ = φ :=
      (σ'.pullback F hInd hdom).slicing.tower_phase_eq Tpb T1 ⟨0, h0lt⟩
    have : IsIso (T.mor₂ ⟨0, h0lt⟩) :=
      (Triangle.isZero₁_iff_isIso₂ _ (T.distinguished ⟨0, h0lt⟩)).mp T.isZero_zero
    let eEG : E ≅ T.grade ⟨0, h0lt⟩ :=
      T.isoLast.symm ≪≫ eqToIso (congr_arg T.obj (Fin.ext (by dsimp; omega)).symm) ≪≫
        asIso (T.mor₂ ⟨0, h0lt⟩)
    exact (σ.slicing.slice φ).prop_of_iso eEG.symm (hph1 ▸ T.grade_mem ⟨0, h0lt⟩)

end BridgelandPreStability
end InducedStability
end Triangulated

/-! ### Section 3: Concrete witnesses on `FGModuleCat.{0} ℚ` and `DerivedCategory.Bounded` -/

section FiniteLengthStabilityWitnesses
attribute [local instance] HasDerivedCategory.standard

/-- Every object of `FGModuleCat.{0} ℚ` has finite categorical length. -/
theorem isFiniteLengthObject_fgRat (V : FGModuleCat.{0} ℚ) : isFiniteLengthObject V := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  let toSub (U : Subobject V) : Submodule ℚ V :=
    LinearMap.range (F.map U.arrow).hom
  have hinj : ∀ U₁ U₂ : Subobject V, toSub U₁ ≤ toSub U₂ → U₁ ≤ U₂ := fun U₁ U₂ hle ↦ by
    have h_inj : Function.Injective (F.map U₂.arrow).hom :=
      (ModuleCat.mono_iff_injective (F.map U₂.arrow)).mp inferInstance
    let f_lin : (U₁ : FGModuleCat.{0} ℚ) →ₗ[ℚ] LinearMap.range (F.map U₂.arrow).hom :=
      LinearMap.codRestrict (LinearMap.range (F.map U₂.arrow).hom) (F.map U₁.arrow).hom
        (fun x ↦ hle ⟨x, rfl⟩)
    let eRange : (U₂ : FGModuleCat.{0} ℚ) ≃ₗ[ℚ] LinearMap.range (F.map U₂.arrow).hom :=
      LinearEquiv.ofInjective (F.map U₂.arrow).hom h_inj
    let g_lin : (U₁ : FGModuleCat.{0} ℚ) →ₗ[ℚ] (U₂ : FGModuleCat.{0} ℚ) :=
      eRange.symm.toLinearMap.comp f_lin
    refine Subobject.le_of_comm (FGModuleCat.ofHom g_lin) ?_
    ext x
    change (F.map U₂.arrow).hom (eRange.symm ⟨(F.map U₁.arrow).hom x, hle ⟨x, rfl⟩⟩) =
      (F.map U₁.arrow).hom x
    exact congr_arg Subtype.val (eRange.apply_symm_apply ⟨(F.map U₁.arrow).hom x, hle ⟨x, rfl⟩⟩)
  let emb : Subobject V ↪o Submodule ℚ V :=
    OrderEmbedding.ofMapLEIff toSub fun U₁ U₂ ↦ ⟨hinj U₁ U₂, fun hle ↦ by
      rintro _ ⟨x, rfl⟩
      refine ⟨(F.map (Subobject.ofLE U₁ U₂ hle)).hom x, ?_⟩
      have hcomp := congr_arg (fun h ↦ (F.map h).hom x) (Subobject.ofLE_arrow hle)
      exact hcomp⟩
  have hwf_lt : WellFoundedLT (Subobject V) :=
    ⟨(OrderEmbedding.wellFounded emb wellFounded_lt).apply⟩
  have hwf_gt : WellFoundedGT (Subobject V) :=
    ⟨(OrderEmbedding.wellFounded emb.dual (wellFounded_lt (α := (Submodule ℚ V)ᵒᵈ))).apply⟩
  exact ⟨(isArtinianObject.is_iff V).mpr hwf_lt, (isNoetherianObject.is_iff V).mpr hwf_gt⟩

/-- Positive witness: every abelian stability function on `FGModuleCat.{0} ℚ` satisfies the
Harder–Narasimhan property via `hasHarderNarasimhan_of_isFiniteLength`. -/
theorem hasHarderNarasimhan_of_fgRat (Z : AbelianStabilityFunction (FGModuleCat.{0} ℚ)) :
    Z.HasHarderNarasimhan :=
  Z.hasHarderNarasimhan_of_isFiniteLength isFiniteLengthObject_fgRat

/-- Every object of `GradedObject Bool (FGModuleCat.{0} ℚ)` has finite categorical length. -/
theorem isFiniteLengthObject_boolGradedRat (V : GradedObject Bool (FGModuleCat.{0} ℚ)) :
    isFiniteLengthObject V := by
  let eF := GradedObject.eval (C := FGModuleCat.{0} ℚ) false
  let eT := GradedObject.eval (C := FGModuleCat.{0} ℚ) true
  let toProd (U : Subobject V) :
      Subobject (V false) × Subobject (V true) :=
    (Subobject.mk (eF.map U.arrow), Subobject.mk (eT.map U.arrow))
  have hinj : ∀ U₁ U₂ : Subobject V, toProd U₁ ≤ toProd U₂ → U₁ ≤ U₂ := fun U₁ U₂ hle ↦ by
    let hf := Subobject.ofMkLEMk (eF.map U₁.arrow) (eF.map U₂.arrow) hle.1
    let ht := Subobject.ofMkLEMk (eT.map U₁.arrow) (eT.map U₂.arrow) hle.2
    let g : (U₁ : GradedObject Bool (FGModuleCat.{0} ℚ)) ⟶ U₂ := fun
      | false => hf
      | true => ht
    refine Subobject.le_of_comm g ?_
    funext b; cases b
    · exact Subobject.ofMkLEMk_comp hle.1
    · exact Subobject.ofMkLEMk_comp hle.2
  let emb : Subobject V ↪o Subobject (V false) × Subobject (V true) :=
    OrderEmbedding.ofMapLEIff toProd fun U₁ U₂ ↦ ⟨hinj U₁ U₂, fun hle ↦
      ⟨Subobject.mk_le_mk_of_comm (eF.map (Subobject.ofLE U₁ U₂ hle))
          (by rw [← eF.map_comp, Subobject.ofLE_arrow]),
       Subobject.mk_le_mk_of_comm (eT.map (Subobject.ofLE U₁ U₂ hle))
          (by rw [← eT.map_comp, Subobject.ofLE_arrow])⟩⟩
  have hfl0 : IsFiniteLengthObject (V false) := isFiniteLengthObject_fgRat (V false)
  have hfl1 : IsFiniteLengthObject (V true) := isFiniteLengthObject_fgRat (V true)
  have _ : WellFoundedLT (Subobject (V false)) := isArtinianObject.prop_of_is (V false)
  have _ : WellFoundedLT (Subobject (V true)) := isArtinianObject.prop_of_is (V true)
  have _ : WellFoundedGT (Subobject (V false)) := isNoetherianObject.prop_of_is (V false)
  have _ : WellFoundedGT (Subobject (V true)) := isNoetherianObject.prop_of_is (V true)
  have hwf_lt : WellFoundedLT (Subobject V) :=
    ⟨(OrderEmbedding.wellFounded emb wellFounded_lt).apply⟩
  have hwf_gt : WellFoundedGT (Subobject V) :=
    ⟨(OrderEmbedding.wellFounded emb.dual
      (wellFounded_lt (α := (Subobject (V false) × Subobject (V true))ᵒᵈ))).apply⟩
  exact ⟨(isArtinianObject.is_iff V).mpr hwf_lt, (isNoetherianObject.is_iff V).mpr hwf_gt⟩

namespace Triangulated

/-- Canonical `EssentiallySmall` instance on
`GradedObject Bool (FGModuleCat.{0} ℚ)`. -/
local instance instEssentiallySmallBoolGradedRatFL :
    EssentiallySmall.{1} (GradedObject Bool (FGModuleCat.{0} ℚ)) :=
  essentiallySmallSelf.{0} _

/-- Canonical `EssentiallySmall` instance on
`DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))`. -/
local instance instEssentiallySmallBoolGradedDerivedRatFL :
    EssentiallySmall.{1} (DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))) :=
  essentiallySmallSelf.{0} _

/-- Positive witness: applying `BridgelandPreStability.exists_induced_of_isFunctorAdmissible` to
`boolGradedBoundedPreStability` on `GradedObject Bool (FGModuleCat.{0} ℚ)` along the identity
functor produces an induced pre-stability condition `σ'` with heart `⟨𝟭(t.heart)⟩` and
`𝟭⁻¹ σ' = σ`. -/
theorem exists_induced_id_boolGradedDerivedRat :
    let D := DerivedCategory.Bounded (GradedObject Bool (FGModuleCat.{0} ℚ))
    let σ := PaperLib.CategoryTheory.Triangulated.boolGradedBoundedPreStability ℚ
      (-1 + Complex.I) (-1)
      (Complex.memSemiClosedUpperHalfPlane_neg_one.add Complex.memSemiClosedUpperHalfPlane_I)
      Complex.memSemiClosedUpperHalfPlane_neg_one
    ∃ (σ' : BridgelandPreStability D) (hdom : σ'.InPullbackDomain (𝟭 D)),
      (σ'.slicing.tStructure 0).heart = ((σ.slicing.tStructure 0).heart.map (𝟭 D)).extClosure ∧
        σ'.pullback (𝟭 D) (Functor.SatisfiesInd.of_faithful (𝟭 D)) hdom = σ := by
  let A := GradedObject Bool (FGModuleCat.{0} ℚ)
  let D := DerivedCategory.Bounded A
  let σ := PaperLib.CategoryTheory.Triangulated.boolGradedBoundedPreStability ℚ
    (-1 + Complex.I) (-1)
    (Complex.memSemiClosedUpperHalfPlane_neg_one.add Complex.memSemiClosedUpperHalfPlane_I)
    Complex.memSemiClosedUpperHalfPlane_neg_one
  let tB := (DerivedCategory.TStructure.t (C := A)).onBounded
  have ht_eq : σ.slicing.tStructure 0 = tB :=
    PaperLib.CategoryTheory.Triangulated.boolGradedBoundedPreStability_slicing_tStructure_zero
      ℚ _ _ _ _
  have hadm : (σ.slicing.tStructure 0).IsFunctorAdmissible (𝟭 D) :=
    ⟨inferInstance, fun {X Y} hX hY _ hn f ↦
      (σ.slicing.tStructure 0).heart_hom_shift_neg_eq_zero (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) f hn,
     fun {_ _} _ _ g ↦ ⟨g, rfl⟩⟩
  have hgen : (ObjectProperty.ofObj (𝟭 D).obj).extClosure = ⊤ := by
    ext X; exact ⟨fun _ ↦ trivial, fun _ ↦ ObjectProperty.le_extClosure _ X ⟨X⟩⟩
  have hfin : ∀ X : (σ.slicing.tStructure 0).heart.FullSubcategory, isFiniteLengthObject X := by
    let F₀ : A ⥤ (σ.slicing.tStructure 0).heart.FullSubcategory :=
      (σ.slicing.tStructure 0).heart.lift
        (TauCeti.DerivedCategory.Bounded.singleFunctor A 0) fun W ↦ by
          rw [ht_eq]
          exact (tB.mem_heart_iff _).mpr
            ⟨(DerivedCategory.TStructure.t.bounded.tStructure_isLE_iff _ _ 0).mpr
              (inferInstance : DerivedCategory.IsLE ((DerivedCategory.singleFunctor A 0).obj W) 0),
             (DerivedCategory.TStructure.t.bounded.tStructure_isGE_iff _ _ 0).mpr
              (inferInstance : DerivedCategory.IsGE ((DerivedCategory.singleFunctor A 0).obj W) 0)⟩
    have _ : F₀.Full :=
      ⟨fun g ↦ ⟨(DerivedCategory.singleFunctor A 0).preimage g.hom.hom,
        ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
          ((DerivedCategory.singleFunctor A 0).map_preimage g.hom.hom))⟩⟩
    have _ : F₀.Faithful :=
      ⟨fun h ↦ (DerivedCategory.singleFunctor A 0).map_injective (congr_arg (·.hom.hom) h)⟩
    have _ : F₀.EssSurj :=
      ⟨fun Y ↦ by
        have hY : tB.heart Y.obj := by rw [← ht_eq]; exact Y.2
        obtain ⟨hleY, hgeY⟩ := (tB.mem_heart_iff Y.obj).mp hY
        have : DerivedCategory.IsLE Y.obj.obj 0 :=
          (DerivedCategory.TStructure.t.bounded.tStructure_isLE_iff _ Y.obj 0).mp hleY
        have : DerivedCategory.IsGE Y.obj.obj 0 :=
          (DerivedCategory.TStructure.t.bounded.tStructure_isGE_iff _ Y.obj 0).mp hgeY
        obtain ⟨W, ⟨eW⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj.obj 0
        exact ⟨W, ⟨(σ.slicing.tStructure 0).heart.isoMk
          (DerivedCategory.TStructure.t.bounded.isoMk eW.symm)⟩⟩⟩
    have : F₀.IsEquivalence := {}
    let eH := F₀.asEquivalence
    intro X
    let V : A := eH.inverse.obj X
    have hVfl : IsFiniteLengthObject V := isFiniteLengthObject_boolGradedRat V
    let toSubV (U : Subobject X) : Subobject V := Subobject.mk (eH.inverse.map U.arrow)
    let emb : Subobject X ↪o Subobject V :=
      OrderEmbedding.ofMapLEIff toSubV fun U₁ U₂ ↦ by
        refine ⟨fun hle ↦ ?_, fun hle ↦ Subobject.mk_le_mk_of_comm
          (eH.inverse.map (Subobject.ofLE U₁ U₂ hle))
          (by rw [← Functor.map_comp, Subobject.ofLE_arrow])⟩
        let g := Subobject.ofMkLEMk (eH.inverse.map U₁.arrow) (eH.inverse.map U₂.arrow) hle
        have hfac : eH.inverse.map (eH.inverse.preimage g ≫ U₂.arrow) =
            eH.inverse.map U₁.arrow := by
          rw [Functor.map_comp, eH.inverse.map_preimage]
          exact Subobject.ofMkLEMk_comp hle
        exact Subobject.le_of_comm (eH.inverse.preimage g) (eH.inverse.map_injective hfac)
    have hwf_lt : WellFoundedLT (Subobject X) :=
      ⟨(OrderEmbedding.wellFounded emb (isArtinianObject.prop_of_is V)).apply⟩
    have hwf_gt : WellFoundedGT (Subobject X) :=
      ⟨(OrderEmbedding.wellFounded emb.dual (isNoetherianObject.prop_of_is V)).apply⟩
    exact ⟨(isArtinianObject.is_iff X).mpr hwf_lt, (isNoetherianObject.is_iff X).mpr hwf_gt⟩
  exact BridgelandPreStability.exists_induced_of_isFunctorAdmissible
    (Functor.SatisfiesInd.of_faithful (𝟭 D)) hgen σ hadm hfin

end Triangulated
end FiniteLengthStabilityWitnesses

end CategoryTheory
