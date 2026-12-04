module

public import PaperLib.Combinatorics.Matroid.SetSemimatroid

/-!
# Tutte and Characteristic Polynomials of Semimatroids

Tutte and characteristic polynomial identities, empty and finite matroid correspondences,
minor laws, and pointed-matroid coning for semimatroids under standard Lean axioms.

## Main declarations
- `eq_emptyOn_of_ground_eq_empty`, `emptyOn_tuttePoly`, `emptyOn_charPoly`, `ofMatroid_rank`,
  `ofMatroid_tuttePoly`, `ofMatroid_charPoly`, `delete_isIndep_iff`, `restrict_isIndep_iff`,
  `contract_isIndep_iff`, `charPoly_eq_aeval_tuttePoly`, `IsLoop.tuttePoly_eq`,
  `IsBridge.tuttePoly_eq`, `tuttePoly_eq_add_of_not_isLoop_of_not_isBridge`,
  `charPoly_eq_X_sub_one_mul_of_pointed`, `pointedMatroid_charPoly`
-/

public section

open Set

namespace Matroid.SetSemimatroid

variable {α : Type*} {S : SetSemimatroid α} {D X Y I B C : Set α} {e d : α}

private lemma tuttePoly_eq_finsum_central (S : SetSemimatroid α) :
    S.tuttePoly = ∑ᶠ X ∈ {X : Set α | S.IsCentral X},
      (MvPolynomial.X 0 - 1) ^ (S.rank - S.rk X) *
        (MvPolynomial.X 1 - 1) ^ (X.ncard - S.rk X) :=
  S.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond (f := fun X ↦
    (MvPolynomial.X 0 - 1) ^ (S.rank - S.rk X) * (MvPolynomial.X 1 - 1) ^ (X.ncard - S.rk X)) _

private lemma charPoly_eq_finsum_central (S : SetSemimatroid α) :
    S.charPoly = ∑ᶠ X ∈ {X : Set α | S.IsCentral X},
      (-1 : Polynomial ℤ) ^ X.ncard * Polynomial.X ^ (S.rank - S.rk X) :=
  S.charPoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun X ↦ (-1 : Polynomial ℤ) ^ X.ncard * Polynomial.X ^ (S.rank - S.rk X)) _

private lemma matroid_tuttePoly_eq_finsum_powerset (M : Matroid α) :
    M.tuttePoly = ∑ᶠ A ∈ 𝒫 M.E,
      (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A :=
  M.tuttePoly_def.trans <| finsum_subtype_eq_finsum_cond (f := fun A ↦
    (MvPolynomial.X 0 - 1) ^ M.corank A * (MvPolynomial.X 1 - 1) ^ M.nullity A) _

private lemma matroid_charPoly_eq_finsum_powerset (M : Matroid α) :
    M.charPoly = ∑ᶠ A ∈ 𝒫 M.E, (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A :=
  M.charPoly_def.trans <| finsum_subtype_eq_finsum_cond
    (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * Polynomial.X ^ M.corank A) _

private lemma map_finsum_mem_of_finite {γ R T F : Type*} [AddCommMonoid R] [AddCommMonoid T]
    [FunLike F R T] [AddMonoidHomClass F R T] (g : F) {s : Set γ} (hs : s.Finite)
    (f : γ → R) : g (∑ᶠ x ∈ s, f x) = ∑ᶠ x ∈ s, g (f x) :=
  (AddMonoidHom.ofClass g).map_finsum_mem f hs

private lemma IsBasis.indep (hB : S.IsBasis B) : S.IsIndep B := (isBasis_def.mp hB).prop

/-! ### 1. Empty Semimatroids and Matroid Correspondence -/

/-- Any semimatroid with empty ground set equals `emptyOn α`. -/
theorem eq_emptyOn_of_ground_eq_empty (hE : S.E = ∅) : S = emptyOn α :=
  SetSemimatroid.ext (hE.trans (emptyOn_ground α).symm)
    (fun _ ↦ by rw [emptyOn_isCentral_iff]; exact
    ⟨fun hX ↦ subset_empty_iff.mp ((S.central_subset_ground hX).trans hE.subset),
      fun hX ↦ hX ▸ S.empty_central⟩) fun _ hX ↦
    by rw [subset_empty_iff.mp ((S.central_subset_ground hX).trans hE.subset),
      S.rk_empty, emptyOn_rk]

/-- The ambient rank of the empty semimatroid is `0`. -/
@[simp] theorem emptyOn_rank (α : Type*) : (emptyOn α).rank = 0 := by
  obtain ⟨_, _, h⟩ := (emptyOn α).exists_central_rk_eq_rank; rw [← h, emptyOn_rk]

/-- The Tutte polynomial of the empty semimatroid is `1`. -/
@[simp] theorem emptyOn_tuttePoly (α : Type*) : (emptyOn α).tuttePoly = 1 := by
  rw [tuttePoly_eq_finsum_central, show {X : Set α | (emptyOn α).IsCentral X} = {∅} by
    ext; simp, finsum_mem_singleton, emptyOn_rank, emptyOn_rk, ncard_empty]; simp

/-- The characteristic polynomial of the empty semimatroid is `1`. -/
@[simp] theorem emptyOn_charPoly (α : Type*) : (emptyOn α).charPoly = 1 := by
  rw [charPoly_eq_finsum_central, show {X : Set α | (emptyOn α).IsCentral X} = {∅} by
    ext; simp, finsum_mem_singleton, ncard_empty, emptyOn_rank, emptyOn_rk]; simp

/-- Any semimatroid with empty ground set has Tutte polynomial `1`. -/
theorem tuttePoly_eq_one_of_ground_eq_empty (hE : S.E = ∅) : S.tuttePoly = 1 :=
  (eq_emptyOn_of_ground_eq_empty hE).symm ▸ emptyOn_tuttePoly α

/-- Any semimatroid with empty ground set has characteristic polynomial `1`. -/
theorem charPoly_eq_one_of_ground_eq_empty (hE : S.E = ∅) : S.charPoly = 1 :=
  (eq_emptyOn_of_ground_eq_empty hE).symm ▸ emptyOn_charPoly α

/-- Independent sets of `ofMatroid M` coincide with independent sets of `M`. -/
theorem ofMatroid_isIndep_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsIndep I ↔ M.Indep I := by
  rw [isIndep_iff, ofMatroid_isCentral_iff]
  refine ⟨fun ⟨hIE, hrk⟩ ↦ ?_, fun hI ↦
    ⟨hI.subset_ground, (ofMatroid_rk_of_subset hI.subset_ground).trans hI.rk_eq_ncard⟩⟩
  rw [ofMatroid_rk_of_subset hIE] at hrk; obtain ⟨B, hB⟩ := M.exists_isBasis I hIE
  exact (eq_of_subset_of_ncard_le hB.subset (by rw [← hB.rk_eq_ncard, hrk])
    (M.set_finite I hIE)) ▸ hB.indep

/-- The associated matroid of `ofMatroid M` recovers `M`. -/
@[simp] theorem toMatroid_ofMatroid (M : Matroid α) [M.Finite] : (ofMatroid M).toMatroid = M :=
  ext_indep (by simp) fun _ _ ↦ by rw [toMatroid_indep_iff, ofMatroid_isIndep_iff]

/-- The ambient rank of `ofMatroid M` equals `M.rank`. -/
@[simp] theorem ofMatroid_rank (M : Matroid α) [M.Finite] : (ofMatroid M).rank = M.rank := by
  rw [← toMatroid_rank, toMatroid_ofMatroid]

/-- Bases of `S` coincide with bases of `S.toMatroid`. -/
theorem toMatroid_isBasis_iff : S.IsBasis B ↔ S.toMatroid.IsBase B := by
  rw [isBasis_def, isBase_iff_maximal_indep,
    show S.toMatroid.Indep = S.IsIndep from funext fun _ ↦ propext toMatroid_indep_iff]

/-- Coloops of `S.toMatroid` coincide with bridges of `S`. -/
theorem toMatroid_isColoop_iff : S.toMatroid.IsColoop e ↔ S.IsBridge e := by
  rw [isColoop_iff_forall_mem_isBase, isBridge_iff]
  refine ⟨fun h ↦ ⟨?_, fun B hB ↦ h (toMatroid_isBasis_iff.mp hB)⟩,
    fun h B hB ↦ h.2 (toMatroid_isBasis_iff.mpr hB)⟩
  obtain ⟨B, hB⟩ := S.toMatroid.exists_isBase
  exact S.central_subset (isIndep_iff.mp (toMatroid_indep_iff.mp hB.indep)).1
    (singleton_subset_iff.mpr (h hB))

/-- Bases of `ofMatroid M` coincide with bases of `M`. -/
theorem ofMatroid_isBasis_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsBasis B ↔ M.IsBase B := by rw [toMatroid_isBasis_iff, toMatroid_ofMatroid]

/-- Circuits of `ofMatroid M` coincide with circuits of `M`. -/
theorem ofMatroid_isCircuit_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsCircuit C ↔ M.IsCircuit C := by
  rw [isCircuit_iff_toMatroid_isCircuit_and_central, toMatroid_ofMatroid, ofMatroid_isCentral_iff]
  exact and_iff_left_of_imp Matroid.IsCircuit.subset_ground

/-- Loops of `ofMatroid M` coincide with loops of `M`. -/
theorem ofMatroid_isLoop_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsLoop e ↔ M.IsLoop e := by
  rw [isLoop_def, ofMatroid_isCircuit_iff, singleton_isCircuit]

/-- Bridges of `ofMatroid M` coincide with coloops of `M`. -/
theorem ofMatroid_isBridge_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsBridge e ↔ M.IsColoop e := by
  rw [← toMatroid_isColoop_iff, toMatroid_ofMatroid]

/-- `ofMatroid M` is loopless if and only if `M` is loopless. -/
theorem ofMatroid_loopless_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).Loopless ↔ M.Loopless := by
  rw [loopless_iff, Matroid.loopless_iff_forall_not_isLoop]; simp only [ofMatroid_isLoop_iff]
  exact ⟨fun h e _ ↦ h e, fun h e he ↦ h e he.mem_ground he⟩

/-- The Tutte polynomial of `ofMatroid M` agrees with `M.tuttePoly`. -/
theorem ofMatroid_tuttePoly (M : Matroid α) [M.Finite] :
    (ofMatroid M).tuttePoly = M.tuttePoly := by
  rw [tuttePoly_eq_finsum_central, matroid_tuttePoly_eq_finsum_powerset]
  refine finsum_mem_congr (Set.ext fun _ ↦ by simp [ofMatroid_isCentral_iff]) fun A hA ↦ ?_
  have := M.rk_add_corank A
  have h2 := M.rk_add_nullity (X := A) (M.ground_finite.subset inter_subset_right)
  rw [inter_eq_self_of_subset_left hA] at h2
  rw [ofMatroid_rank, ofMatroid_rk_of_subset hA, show M.rank - M.rk A = M.corank A by omega,
    show A.ncard - M.rk A = M.nullity A by omega]

/-- The characteristic polynomial of `ofMatroid M` agrees with `M.charPoly`. -/
theorem ofMatroid_charPoly (M : Matroid α) [M.Finite] :
    (ofMatroid M).charPoly = M.charPoly := by
  rw [charPoly_eq_finsum_central, matroid_charPoly_eq_finsum_powerset]
  refine finsum_mem_congr (Set.ext fun _ ↦ by simp [ofMatroid_isCentral_iff]) fun A hA ↦ ?_
  have := M.rk_add_corank A
  rw [ofMatroid_rank, ofMatroid_rk_of_subset hA, show M.rank - M.rk A = M.corank A by omega]

/-! ### 2. Minor Correspondence Lemmas -/

/-- A subset is a basis of `S` iff it is independent and has cardinality `S.rank`. -/
theorem isBasis_iff_isIndep_and_ncard_eq_rank :
    S.IsBasis B ↔ S.IsIndep B ∧ B.ncard = S.rank := by
  refine ⟨fun hB ↦ ⟨hB.indep, hB.ncard_eq_rank⟩, fun ⟨hB, hcard⟩ ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hB.exists_isBasis_superset
  rwa [eq_of_subset_of_ncard_le hBB' (by rw [hB'.ncard_eq_rank, hcard])
    (S.central_finite (isIndep_iff.mp hB'.indep).1)]

/-- A loop of `S` cannot be a bridge of `S`. -/
theorem IsLoop.not_isBridge (he : S.IsLoop e) : ¬ S.IsBridge e := fun hb ↦ by
  obtain ⟨B, hB⟩ := S.exists_isBasis
  have hI := isIndep_iff.mp
    (hB.indep.subset (singleton_subset_iff.mpr ((isBridge_iff.mp hb).2 hB)))
  rw [ncard_singleton, (isLoop_iff.mp he).2] at hI; omega

private lemma delete_rk_eq_iff (P : ℕ → ℕ → Prop) :
    ((S.delete D).IsCentral X ∧ P ((S.delete D).rk X) X.ncard) ↔
      Disjoint X D ∧ S.IsCentral X ∧ P (S.rk X) X.ncard := by
  rw [delete_isCentral_iff]; refine ⟨fun ⟨⟨hXE, hXC⟩, hP⟩ ↦
    ⟨disjoint_sdiff_left.mono_left hXE, hXC, by rwa [← delete_rk_of_central
      (delete_isCentral_iff.mpr ⟨hXE, hXC⟩)]⟩, fun ⟨hd, hXC, hP⟩ ↦
    ⟨⟨subset_sdiff.mpr ⟨S.central_subset_ground hXC, hd⟩, hXC⟩, by rwa [delete_rk_of_central
      (delete_isCentral_iff.mpr ⟨subset_sdiff.mpr ⟨S.central_subset_ground hXC, hd⟩, hXC⟩)]⟩⟩

/-- Independence in `S.delete D` means independence in `S` disjoint from `D`. -/
theorem delete_isIndep_iff : (S.delete D).IsIndep I ↔ Disjoint I D ∧ S.IsIndep I := by
  rw [isIndep_iff, isIndep_iff]; exact delete_rk_eq_iff (· = ·)

private lemma delete_isDep_iff : (S.delete D).IsDep X ↔ Disjoint X D ∧ S.IsDep X := by
  rw [isDep_iff, isDep_iff]; exact delete_rk_eq_iff (· < ·)

/-- Circuits of `S.delete D` are the circuits of `S` disjoint from `D`. -/
theorem delete_isCircuit_iff : (S.delete D).IsCircuit C ↔ Disjoint C D ∧ S.IsCircuit C := by
  rw [isCircuit_def, isCircuit_def]
  refine ⟨fun hC ↦ ?_, fun ⟨hdisj, hC⟩ ↦ ⟨delete_isDep_iff.mpr ⟨hdisj, hC.prop⟩,
    fun _ hC' hCC' ↦ hC.2 (delete_isDep_iff.mp hC').2 hCC'⟩⟩
  obtain ⟨hdisj, hCD⟩ := delete_isDep_iff.mp hC.prop
  exact ⟨hdisj, hCD, fun _ hC' hCC' ↦
    hC.2 (delete_isDep_iff.mpr ⟨hdisj.mono_left hCC', hC'⟩) hCC'⟩

/-- Loops of `S.delete D` are the loops of `S` outside `D`. -/
theorem delete_isLoop_iff : (S.delete D).IsLoop e ↔ e ∉ D ∧ S.IsLoop e := by
  rw [isLoop_def, isLoop_def, delete_isCircuit_iff, disjoint_singleton_left]

/-- Deleting any subset preserves looplessness. -/
theorem delete_loopless (hl : S.Loopless) (D : Set α) : (S.delete D).Loopless := by
  rw [loopless_iff] at hl ⊢; exact fun e he ↦ hl e (delete_isLoop_iff.mp he).2

/-- A bridge of `S` remains a bridge in `S.delete D` whenever `e ∉ D`. -/
theorem IsBridge.delete (he : S.IsBridge e) (hed : e ∉ D) : (S.delete D).IsBridge e := by
  obtain ⟨heC, heB⟩ := isBridge_iff.mp he
  rw [isBridge_iff, delete_isCentral_iff, singleton_subset_iff]
  refine ⟨⟨⟨S.central_subset_ground heC rfl, hed⟩, heC⟩, fun B hB ↦ ?_⟩
  obtain ⟨hdisj, hBind⟩ := delete_isIndep_iff.mp hB.indep
  obtain ⟨B', hB', hBB'⟩ := hBind.exists_isBasis_superset
  exact (isBasis_def.mp hB).mem_of_prop_insert (delete_isIndep_iff.mpr
    ⟨disjoint_insert_left.mpr ⟨hed, hdisj⟩, hB'.indep.subset (insert_subset (heB hB') hBB')⟩)

/-- A bridge of `S` remains a bridge in `S.delete {d}` for every `e ≠ d`. -/
theorem IsBridge.delete_singleton (he : S.IsBridge e) (hne : e ≠ d) :
    (S.delete {d}).IsBridge e := he.delete (by simpa using hne)

/-- Deleting a bridge `d` preserves and reflects bridge status at every `e ≠ d`. -/
theorem delete_isBridge_iff_of_isBridge {e d : α} (hne : e ≠ d) (hd : S.IsBridge d) :
    (S.delete {d}).IsBridge e ↔ S.IsBridge e := by
  refine ⟨fun he ↦ ?_, fun he ↦ he.delete_singleton hne⟩
  obtain ⟨heC, heB⟩ := isBridge_iff.mp he; rw [isBridge_iff]
  refine ⟨(delete_isCentral_iff.mp heC).2, fun B hB ↦ ?_⟩
  have hdB : d ∈ B := (isBridge_iff.mp hd).2 hB; have := hd.one_le_rank
  have := ncard_sdiff_singleton_add_one hdB (S.central_finite (isIndep_iff.mp hB.indep).1)
  exact (heB (isBasis_iff_isIndep_and_ncard_eq_rank.mpr ⟨delete_isIndep_iff.mpr
    ⟨disjoint_sdiff_left, hB.indep.subset sdiff_subset⟩,
    by rw [hd.delete_singleton_rank, ← hB.ncard_eq_rank]; omega⟩)).1

/-- Independence in `S.restrict X hX` means independence in `S` contained in `X`. -/
theorem restrict_isIndep_iff (hX : S.IsCentral X) :
    (S.restrict X hX).IsIndep I ↔ I ⊆ X ∧ S.IsIndep I := by
  rw [isIndep_iff, isIndep_iff, restrict_isCentral_iff]
  exact ⟨fun ⟨⟨hIX, hIC⟩, hrk⟩ ↦ ⟨hIX, hIC, by rwa [← restrict_rk_of_central hX
    ((restrict_isCentral_iff hX).mpr ⟨hIX, hIC⟩)]⟩, fun ⟨hIX, hIC, hrk⟩ ↦ ⟨⟨hIX, hIC⟩, by
    rwa [restrict_rk_of_central hX ((restrict_isCentral_iff hX).mpr ⟨hIX, hIC⟩)]⟩⟩

/-- Circuits of `S.restrict X hX` are the circuits of `S` contained in `X`. -/
theorem restrict_isCircuit_iff (hX : S.IsCentral X) :
    (S.restrict X hX).IsCircuit C ↔ C ⊆ X ∧ S.IsCircuit C := by
  rw [restrict_eq_delete_sdiff hX, delete_isCircuit_iff]
  exact ⟨fun ⟨hdisj, hC⟩ ↦ ⟨fun x hx ↦ by_contra fun hxX ↦ disjoint_left.mp hdisj hx
    ⟨S.central_subset_ground (isDep_iff.mp (isCircuit_def.mp hC).prop).1 hx, hxX⟩, hC⟩,
    fun ⟨hCX, hC⟩ ↦ ⟨disjoint_left.mpr fun _ hx hxs ↦ hxs.2 (hCX hx), hC⟩⟩

/-- Loops of `S.restrict X hX` are the loops of `S` lying in `X`. -/
theorem restrict_isLoop_iff (hX : S.IsCentral X) :
    (S.restrict X hX).IsLoop e ↔ e ∈ X ∧ S.IsLoop e := by
  rw [isLoop_def, isLoop_def, restrict_isCircuit_iff hX, singleton_subset_iff]

/-- Restriction preserves looplessness. -/
theorem restrict_loopless (hX : S.IsCentral X) (hl : S.Loopless) : (S.restrict X hX).Loopless :=
  (restrict_eq_delete_sdiff hX) ▸ delete_loopless hl _

/-- Independence in `S.contract X hX` via disjoint union with `X`. -/
theorem contract_isIndep_iff (hX : S.IsCentral X) :
    (S.contract X hX).IsIndep I ↔
      Disjoint I X ∧ S.IsCentral (I ∪ X) ∧ S.rk (I ∪ X) = S.rk X + I.ncard := by
  rw [isIndep_iff, contract_isCentral_iff]
  refine ⟨fun ⟨⟨hIE, hIC⟩, hrk⟩ ↦ ?_, fun ⟨hdisj, hIC, hrk⟩ ↦ ?_⟩
  · rw [contract_rk_of_central hX ((contract_isCentral_iff hX).mpr ⟨hIE, hIC⟩)] at hrk
    have := S.rk_mono hX hIC subset_union_right
    exact ⟨disjoint_sdiff_left.mono_left hIE, hIC, by omega⟩
  · have hIE := subset_sdiff.mpr ⟨subset_union_left.trans (S.central_subset_ground hIC), hdisj⟩
    exact ⟨⟨hIE, hIC⟩, by rw [contract_rk_of_central hX ((contract_isCentral_iff hX).mpr
      ⟨hIE, hIC⟩), hrk, Nat.add_sub_cancel_left]⟩

/-- Independence in `S.contract X hX` via union with an independent basis `B` of `X`. -/
theorem contract_isIndep_iff_of_isBasis (hX : S.IsCentral X) (hB : S.IsIndep B)
    (hBX : B ⊆ X) (hBrk : B.ncard = S.rk X) :
    (S.contract X hX).IsIndep I ↔ I ⊆ S.E \ X ∧ S.IsIndep (I ∪ B) := by
  rw [contract_isIndep_iff hX]
  refine ⟨fun ⟨hdisj, hIC, hrk⟩ ↦ ?_, fun ⟨hIE, hIB⟩ ↦ ?_⟩
  · have hIBC := S.central_subset hIC (union_subset_union_right I hBX)
    have hsub := S.rk_submod hIBC hX (by rwa [union_assoc, union_eq_self_of_subset_left hBX])
    rw [union_inter_distrib_right, hdisj.inter_eq, empty_union, inter_eq_self_of_subset_left hBX,
      union_assoc, union_eq_self_of_subset_left hBX, hrk, (isIndep_iff.mp hB).2, hBrk] at hsub
    have hcard := ncard_union_eq (hdisj.mono_right hBX)
      ((S.central_finite hIC).subset subset_union_left) (S.central_finite (isIndep_iff.mp hB).1)
    have hle := S.rk_le_ncard hIBC; rw [hcard, hBrk] at hle
    exact ⟨subset_sdiff.mpr ⟨subset_union_left.trans (S.central_subset_ground hIC), hdisj⟩,
      isIndep_iff.mpr ⟨hIBC, by rw [hcard, hBrk]; omega⟩⟩
  · have hdisj : Disjoint I X := disjoint_sdiff_left.mono_left hIE
    obtain ⟨hIBC, hIBrk⟩ := isIndep_iff.mp hIB
    have hinter : (I ∪ B) ∩ X = B := by
      rw [union_inter_distrib_right, hdisj.inter_eq, empty_union,
        inter_eq_self_of_subset_left hBX]
    have hcard := ncard_union_eq (hdisj.mono_right hBX)
      ((S.central_finite hIBC).subset subset_union_left) (S.central_finite (isIndep_iff.mp hB).1)
    have hIC : S.IsCentral (I ∪ X) := by
      have hu := S.central_union_of_rk_eq_inter hX hIBC (by rw [inter_comm, hinter,
        (isIndep_iff.mp hB).2, hBrk])
      rwa [← union_assoc, union_comm X I, union_assoc, union_eq_self_of_subset_right hBX] at hu
    have hsub := S.rk_submod hIBC hX (by rwa [union_assoc, union_eq_self_of_subset_left hBX])
    have hmono := S.rk_mono hIBC hIC (union_subset_union_right I hBX)
    rw [hinter, union_assoc, union_eq_self_of_subset_left hBX, hIBrk, hcard, hBrk] at hsub
    rw [hIBrk, hcard, hBrk] at hmono
    have := (isIndep_iff.mp hB).2.trans hBrk; exact ⟨hdisj, hIC, by omega⟩

/-- Contracting a loop equals deleting it. -/
theorem contract_singleton_eq_delete_of_isLoop (he : S.IsLoop e) :
    S.contract {e} (isLoop_iff.mp he).1 = S.delete {e} := by
  refine SetSemimatroid.ext (by rw [contract_ground, delete_ground]) (fun Y ↦ ?_) fun Y hY ↦ ?_
  · rw [contract_isCentral_iff, delete_isCentral_iff, union_singleton]
    exact ⟨fun ⟨hY, hYi⟩ ↦ ⟨hY, S.central_subset hYi (subset_insert e Y)⟩,
      fun ⟨hY, hYc⟩ ↦ ⟨hY, he.central_insert hYc⟩⟩
  · have hYc := S.central_subset ((contract_isCentral_iff _).mp hY).2 subset_union_left
    rw [contract_rk_of_central _ hY,
      delete_rk_of_central (delete_isCentral_iff.mpr ⟨((contract_isCentral_iff _).mp hY).1, hYc⟩),
      union_singleton, (isLoop_iff.mp he).2, he.rk_insert hYc, Nat.sub_zero]

private lemma rk_singleton_eq_one_of_not_isLoop (hC : S.IsCentral {e}) (hnl : ¬ S.IsLoop e) :
    S.rk {e} = 1 := by
  have := S.rk_le_ncard hC; rw [ncard_singleton] at this
  have : S.rk {e} ≠ 0 := fun h0 ↦ hnl (isLoop_iff.mpr ⟨hC, h0⟩); omega

/-- Contracting a bridge equals deleting it. -/
theorem IsBridge.contract_singleton_eq_delete (he : S.IsBridge e) :
    S.contract {e} (isBridge_iff.mp he).1 = S.delete {e} := by
  have heC := (isBridge_iff.mp he).1
  refine SetSemimatroid.ext (by rw [contract_ground, delete_ground]) (fun Y ↦ ?_) fun Y hY ↦ ?_
  · rw [contract_isCentral_iff, delete_isCentral_iff, union_singleton]
    exact ⟨fun ⟨hY, hYi⟩ ↦ ⟨hY, S.central_subset hYi (subset_insert e Y)⟩,
      fun ⟨hY, hYc⟩ ↦ ⟨hY, he.central_insert (delete_isCentral_iff.mpr ⟨hY, hYc⟩)⟩⟩
  · have hYd : (S.delete {e}).IsCentral Y := delete_isCentral_iff.mpr
      ⟨((contract_isCentral_iff heC).mp hY).1,
        S.central_subset ((contract_isCentral_iff heC).mp hY).2 subset_union_left⟩
    rw [contract_rk_of_central heC hY, delete_rk_of_central hYd, union_singleton,
      he.rk_insert hYd, rk_singleton_eq_one_of_not_isLoop heC fun hl ↦ hl.not_isBridge he,
      Nat.add_sub_cancel]

/-- Contracting a non-loop central singleton drops ambient rank by `1`. -/
theorem contract_singleton_rank (hC : S.IsCentral {e}) (hnl : ¬ S.IsLoop e) :
    (S.contract {e} hC).rank + 1 = S.rank := by
  have hrk1 := rk_singleton_eq_one_of_not_isLoop hC hnl
  have := hrk1 ▸ S.rk_le_rank hC; rw [contract_rank hC, hrk1]; omega

private lemma exists_isBasis_subset_union_aux (hB : S.IsBasis B) (hI : S.IsIndep I)
    (J : Set α) (hJ : S.IsIndep J) (hJsub : J ⊆ I ∪ B) :
    ∃ B', S.IsBasis B' ∧ J ⊆ B' ∧ B' ⊆ I ∪ B := by
  by_cases hcard : J.ncard = S.rank
  · exact ⟨J, isBasis_iff_isIndep_and_ncard_eq_rank.mpr ⟨hJ, hcard⟩, Subset.rfl, hJsub⟩
  · obtain ⟨hJC, hJrk⟩ := isIndep_iff.mp hJ; obtain ⟨hBC, hBrk⟩ := isIndep_iff.mp hB.indep
    have hlt : S.rk J < S.rk B := by
      have := S.rk_le_rank hJC; rw [hBrk, hB.ncard_eq_rank]; omega
    obtain ⟨x, hx, hxC, hxrk⟩ := S.exists_central_insert_rk_eq_add_one hJC hBC hlt
    obtain ⟨B', hB', hJB', hB'sub⟩ := exists_isBasis_subset_union_aux hB hI (insert x J)
      (isIndep_iff.mpr ⟨hxC, by rw [hxrk, hJrk, ncard_insert_of_notMem hx.2
        (S.central_finite hJC)]⟩) (insert_subset (Or.inr hx.1) hJsub)
    exact ⟨B', hB', (subset_insert x J).trans hJB', hB'sub⟩
termination_by S.rank - J.ncard
decreasing_by
  have hJC := (isIndep_iff.mp hJ).1; have := (isIndep_iff.mp hJ).2 ▸ S.rk_le_rank hJC
  rw [ncard_insert_of_notMem hx.2 (S.central_finite hJC)]; omega

/-- Contracting a central singleton `{d}` preserves and reflects bridge status at `e ≠ d`. -/
theorem contract_singleton_isBridge_iff {e d : α} (hC : S.IsCentral {d}) (hne : e ≠ d) :
    (S.contract {d} hC).IsBridge e ↔ S.IsBridge e := by
  by_cases hd : S.IsLoop d
  · rw [contract_singleton_eq_delete_of_isLoop hd]
    refine ⟨fun he ↦ ?_, fun he ↦ he.delete_singleton hne⟩
    obtain ⟨heC, heB⟩ := isBridge_iff.mp he; rw [isBridge_iff]
    refine ⟨(delete_isCentral_iff.mp heC).2, fun B hB ↦ ?_⟩
    have hdB : d ∉ B := fun h ↦ by
      have := isIndep_iff.mp (hB.indep.subset (singleton_subset_iff.mpr h))
      rw [ncard_singleton, (isLoop_iff.mp hd).2] at this; omega
    exact heB (isBasis_iff_isIndep_and_ncard_eq_rank.mpr
      ⟨delete_isIndep_iff.mpr ⟨disjoint_singleton_right.mpr hdB, hB.indep⟩,
        by rw [delete_singleton_rank_of_not_isBridge hd.not_isBridge, hB.ncard_eq_rank]⟩)
  · have hrk1 := rk_singleton_eq_one_of_not_isLoop hC hd
    have hd_ind : S.IsIndep {d} := isIndep_iff.mpr ⟨hC, by rw [ncard_singleton, hrk1]⟩
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨heC, heB⟩ := isBridge_iff.mp he; rw [isBridge_iff]
      refine ⟨S.central_subset (contract_isCentral_iff hC |>.mp heC).2 subset_union_left,
        fun B hB ↦ ?_⟩
      obtain ⟨B', hB', hdB', hB'sub⟩ :=
        exists_isBasis_subset_union_aux hB hd_ind {d} hd_ind subset_union_left
      have hB'd : d ∈ B' := hdB' rfl; have hB'C := (isIndep_iff.mp hB'.indep).1
      have hconB : (S.contract {d} hC).IsBasis (B' \ {d}) := by
        rw [isBasis_iff_isIndep_and_ncard_eq_rank, contract_isIndep_iff hC]
        have := contract_singleton_rank hC hd
        have hcard :=
          hB'.ncard_eq_rank ▸ ncard_sdiff_singleton_add_one hB'd (S.central_finite hB'C)
        exact ⟨⟨disjoint_sdiff_left,
          by rwa [sdiff_union_of_subset (singleton_subset_iff.mpr hB'd)],
          by rw [sdiff_union_of_subset (singleton_subset_iff.mpr hB'd),
            (isIndep_iff.mp hB'.indep).2, hB'.ncard_eq_rank, hrk1]; omega⟩, by omega⟩
      exact (hB'sub (heB hconB).1).elim (fun h ↦ (hne h).elim) id
    · obtain ⟨heC, heB⟩ := isBridge_iff.mp he
      obtain ⟨B₀, hB₀, hdB₀⟩ := hd_ind.exists_isBasis_superset
      rw [isBridge_iff, contract_isCentral_iff]
      refine ⟨⟨subset_sdiff.mpr ⟨S.central_subset_ground heC, disjoint_singleton.mpr hne⟩,
        S.central_subset (isIndep_iff.mp hB₀.indep).1
          (union_subset (singleton_subset_iff.mpr (heB hB₀)) hdB₀)⟩, fun B hB ↦ ?_⟩
      obtain ⟨hdisj, hBC, hrk⟩ := (contract_isIndep_iff hC).mp hB.indep
      have hcard : (B ∪ {d}).ncard = B.ncard + 1 := by
        rw [union_singleton, ncard_insert_of_notMem (disjoint_right.mp hdisj rfl)
          ((S.central_finite hBC).subset subset_union_left)]
      have := contract_singleton_rank hC hd; rw [hB.ncard_eq_rank] at hcard hrk
      exact (heB (isBasis_iff_isIndep_and_ncard_eq_rank.mpr ⟨isIndep_iff.mpr
        ⟨hBC, by rw [hrk, hrk1, hcard]; omega⟩, by omega⟩)).elim id fun h ↦ (hne h).elim

/-! ### 3. Tutte and Characteristic Polynomial Identities -/

/-- Characteristic polynomial specialization: `χ_S(t) = (-1)^{r(S)} T_S(1 - t, 0)`. -/
theorem charPoly_eq_aeval_tuttePoly :
    S.charPoly =
      (-1 : Polynomial ℤ) ^ S.rank * MvPolynomial.aeval ![1 - Polynomial.X, 0] S.tuttePoly := by
  rw [charPoly_eq_finsum_central, tuttePoly_eq_finsum_central,
    map_finsum_mem_of_finite (MvPolynomial.aeval ![1 - Polynomial.X, (0 : Polynomial ℤ)])
      S.central_setOf_finite, mul_finsum_mem]
  refine finsum_mem_congr rfl fun X hX ↦ ?_
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_sub_cancel_left, zero_sub]
  have := S.rk_le_rank hX; have := S.rk_le_ncard hX
  have hsign : (-1 : Polynomial ℤ) ^ S.rank * (-1) ^ (S.rank - S.rk X) *
      (-1) ^ (X.ncard - S.rk X) = (-1 : Polynomial ℤ) ^ X.ncard := by
    rw [← pow_add, ← pow_add, show S.rank + (S.rank - S.rk X) + (X.ncard - S.rk X) =
      X.ncard + 2 * (S.rank - S.rk X) by omega, pow_add, pow_mul]; simp
  rw [← hsign, neg_eq_neg_one_mul (Polynomial.X : Polynomial ℤ), mul_pow]; ring

private lemma finsum_mem_central_split {M : Type*} [AddCommMonoid M] (S : SetSemimatroid α)
    (he : S.IsCentral {e}) (f : Set α → M) :
    ∑ᶠ X ∈ {X : Set α | S.IsCentral X}, f X =
      (∑ᶠ X ∈ {X : Set α | (S.delete {e}).IsCentral X}, f X) +
        ∑ᶠ Y ∈ {Y : Set α | (S.contract {e} he).IsCentral Y}, f (insert e Y) := by
  have hpart : {X : Set α | S.IsCentral X} =
      {X | (S.delete {e}).IsCentral X} ∪ (insert e '' {Y | (S.contract {e} he).IsCentral Y}) := by
    ext X; simp only [mem_ofPred_eq, mem_union, mem_image, delete_isCentral_iff,
      contract_isCentral_iff]
    refine ⟨fun hX ↦ ?_, fun h ↦ h.elim And.right fun ⟨Y, ⟨_, hY⟩, hYe⟩ ↦
      hYe ▸ union_singleton ▸ hY⟩
    by_cases heX : e ∈ X
    · exact Or.inr ⟨X \ {e}, ⟨subset_sdiff.mpr ⟨sdiff_subset.trans (S.central_subset_ground hX),
        disjoint_sdiff_left⟩, by rwa [union_singleton, insert_sdiff_singleton,
        insert_eq_of_mem heX]⟩, by rw [insert_sdiff_singleton, insert_eq_of_mem heX]⟩
    · exact Or.inl ⟨subset_sdiff.mpr
        ⟨S.central_subset_ground hX, disjoint_singleton_right.mpr heX⟩, hX⟩
  have hdisj : Disjoint {X | (S.delete {e}).IsCentral X}
      (insert e '' {Y | (S.contract {e} he).IsCentral Y}) :=
    disjoint_left.mpr fun _ hX ⟨Y, _, hY⟩ ↦ ((delete_isCentral_iff.mp hX).1
      (hY ▸ mem_insert e Y)).2 rfl
  have hm {Z} (hZ : (S.contract {e} he).IsCentral Z) : e ∉ Z :=
    fun m ↦ ((contract_isCentral_iff he).mp hZ).1 m |>.2 rfl
  have hinj : InjOn (insert e) {Y : Set α | (S.contract {e} he).IsCentral Y} := fun _ h₁ _ h₂
      h ↦ by simpa [insert_sdiff_self_of_notMem (hm h₁), insert_sdiff_self_of_notMem (hm h₂)]
        using congr_arg (· \ {e}) h
  rw [hpart, finsum_mem_union hdisj (S.delete {e}).central_setOf_finite
    ((S.contract {e} he).central_setOf_finite.image (insert e)), finsum_mem_image hinj]

/-- Loop deletion law for `tuttePoly`: `T_S(x, y) = y T_{S \setminus \{e\}}(x, y)`. -/
theorem IsLoop.tuttePoly_eq_deleteElem (he : S.IsLoop e) :
    S.tuttePoly = MvPolynomial.X 1 * (S.delete {e}).tuttePoly := by
  rw [tuttePoly_eq_finsum_central, (S.delete {e}).tuttePoly_eq_finsum_central,
    finsum_mem_central_split S (isLoop_iff.mp he).1, contract_singleton_eq_delete_of_isLoop he,
    ← finsum_mem_add_distrib (S.delete {e}).central_setOf_finite, mul_finsum_mem]
  refine finsum_mem_congr rfl fun Y hY ↦ ?_
  have hYC := (delete_isCentral_iff.mp hY).2; have := S.rk_le_ncard hYC
  rw [delete_singleton_rank_of_not_isBridge he.not_isBridge, delete_rk_of_central hY,
    he.rk_insert hYC, ncard_insert_of_notMem (fun h ↦ ((delete_isCentral_iff.mp hY).1 h).2 rfl)
      (S.central_finite hYC), show Y.ncard + 1 - S.rk Y = (Y.ncard - S.rk Y) + 1 by omega,
    pow_succ]; ring

/-- Loop contraction law for `tuttePoly`: `T_S(x, y) = y T_{S / \{e\}}(x, y)`. -/
theorem IsLoop.tuttePoly_eq (he : S.IsLoop e) :
    S.tuttePoly = MvPolynomial.X 1 * (S.contract {e} (isLoop_iff.mp he).1).tuttePoly := by
  rw [contract_singleton_eq_delete_of_isLoop he, he.tuttePoly_eq_deleteElem]

/-- Bridge deletion law for `tuttePoly`: `T_S(x, y) = x T_{S \setminus \{e\}}(x, y)`. -/
theorem IsBridge.tuttePoly_eq (he : S.IsBridge e) :
    S.tuttePoly = MvPolynomial.X 0 * (S.delete {e}).tuttePoly := by
  have := he.one_le_rank; have := he.delete_singleton_rank
  rw [tuttePoly_eq_finsum_central, (S.delete {e}).tuttePoly_eq_finsum_central,
    finsum_mem_central_split S (isBridge_iff.mp he).1, he.contract_singleton_eq_delete,
    ← finsum_mem_add_distrib (S.delete {e}).central_setOf_finite, mul_finsum_mem]
  refine finsum_mem_congr rfl fun Y hY ↦ ?_
  have hrkY := delete_rk_of_central hY; have := hrkY.symm.trans_le ((S.delete {e}).rk_le_rank hY)
  rw [hrkY, he.rk_insert hY, ncard_insert_of_notMem
    (fun h ↦ ((delete_isCentral_iff.mp hY).1 h).2 rfl)
    (S.central_finite (delete_isCentral_iff.mp hY).2),
    show S.rank - S.rk Y = ((S.delete {e}).rank - S.rk Y) + 1 by omega,
    show S.rank - (S.rk Y + 1) = (S.delete {e}).rank - S.rk Y by omega,
    Nat.add_sub_add_right, pow_succ]; ring

/-- Deletion--contraction recurrence for `tuttePoly` at a central ordinary element `e`. -/
theorem tuttePoly_eq_add_of_not_isLoop_of_not_isBridge (he : S.IsCentral {e})
    (hl : ¬ S.IsLoop e) (hb : ¬ S.IsBridge e) :
    S.tuttePoly = (S.delete {e}).tuttePoly + (S.contract {e} he).tuttePoly := by
  have hrk1 := rk_singleton_eq_one_of_not_isLoop he hl
  have hrk_con := contract_singleton_rank he hl
  rw [tuttePoly_eq_finsum_central, (S.delete {e}).tuttePoly_eq_finsum_central,
    (S.contract {e} he).tuttePoly_eq_finsum_central, finsum_mem_central_split S he]
  refine congr_arg₂ (· + ·) (finsum_mem_congr rfl fun X hX ↦ by
      rw [delete_singleton_rank_of_not_isBridge hb, delete_rk_of_central hX])
    (finsum_mem_congr rfl fun Y hY ↦ ?_)
  obtain ⟨hYE, hYC⟩ := (contract_isCentral_iff he).mp hY
  have heY : e ∉ Y := fun h ↦ (hYE h).2 rfl
  have hYfin : Y.Finite := (S.central_finite hYC).subset subset_union_left
  have hInsC : S.IsCentral (insert e Y) := union_singleton (a := e) (s := Y) ▸ hYC
  have := hrk1 ▸ S.rk_mono he hInsC (singleton_subset_iff.mpr (mem_insert e Y))
  have := S.rk_le_rank hInsC; have := ncard_insert_of_notMem heY hYfin ▸ S.rk_le_ncard hInsC
  rw [contract_rk_of_central he hY, union_singleton, hrk1, ncard_insert_of_notMem heY hYfin,
    show (S.contract {e} he).rank - (S.rk (insert e Y) - 1) = S.rank - S.rk (insert e Y) by omega,
    show Y.ncard - (S.rk (insert e Y) - 1) = Y.ncard + 1 - S.rk (insert e Y) by omega]

/-- Deletion invariance for `tuttePoly` at a non-central singleton `{e}`. -/
theorem tuttePoly_eq_delete_of_not_isCentral (he : ¬ S.IsCentral {e}) :
    S.tuttePoly = (S.delete {e}).tuttePoly := by
  have hset : {X : Set α | S.IsCentral X} = {X : Set α | (S.delete {e}).IsCentral X} := by
    ext X; rw [mem_ofPred_eq, mem_ofPred_eq, delete_isCentral_iff]
    exact ⟨fun hX ↦ ⟨subset_sdiff.mpr ⟨S.central_subset_ground hX, disjoint_singleton_right.mpr
      fun h ↦ he (S.central_subset hX (singleton_subset_iff.mpr h))⟩, hX⟩, And.right⟩
  rw [tuttePoly_eq_finsum_central, (S.delete {e}).tuttePoly_eq_finsum_central]
  exact finsum_mem_congr hset fun X hX ↦ by
    rw [delete_singleton_rank_of_not_isBridge fun hb ↦ he (isBridge_iff.mp hb).1,
      delete_rk_of_central hX]

/-- If `S` has a loop, its characteristic polynomial vanishes. -/
theorem IsLoop.charPoly_eq_zero (he : S.IsLoop e) : S.charPoly = 0 := by
  rw [charPoly_eq_aeval_tuttePoly, he.tuttePoly_eq_deleteElem, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero]

/-- Bridge recurrence for `charPoly`: `χ_S(t) = (t - 1) χ_{S \setminus \{e\}}(t)`. -/
theorem IsBridge.charPoly_eq (he : S.IsBridge e) :
    S.charPoly = (Polynomial.X - 1) * (S.delete {e}).charPoly := by
  have := he.one_le_rank; have := he.delete_singleton_rank
  rw [charPoly_eq_aeval_tuttePoly, (S.delete {e}).charPoly_eq_aeval_tuttePoly, he.tuttePoly_eq,
    show S.rank = (S.delete {e}).rank + 1 by omega, pow_succ, map_mul, MvPolynomial.aeval_X,
    Matrix.cons_val_zero]; ring

/-- Deletion--contraction recurrence for `charPoly` at a central ordinary element `e`. -/
theorem charPoly_eq_sub_of_not_isLoop_of_not_isBridge (he : S.IsCentral {e})
    (hl : ¬ S.IsLoop e) (hb : ¬ S.IsBridge e) :
    S.charPoly = (S.delete {e}).charPoly - (S.contract {e} he).charPoly := by
  rw [charPoly_eq_aeval_tuttePoly, (S.delete {e}).charPoly_eq_aeval_tuttePoly,
    (S.contract {e} he).charPoly_eq_aeval_tuttePoly,
    tuttePoly_eq_add_of_not_isLoop_of_not_isBridge he hl hb,
    delete_singleton_rank_of_not_isBridge hb, ← contract_singleton_rank he hl, pow_succ,
    map_add]; ring

/-- Deletion invariance for `charPoly` at a non-central singleton `{e}`. -/
theorem charPoly_eq_delete_of_not_isCentral (he : ¬ S.IsCentral {e}) :
    S.charPoly = (S.delete {e}).charPoly := by
  have hnb : ¬ S.IsBridge e := fun hb ↦ he (isBridge_iff.mp hb).1
  rw [charPoly_eq_aeval_tuttePoly, (S.delete {e}).charPoly_eq_aeval_tuttePoly,
    delete_singleton_rank_of_not_isBridge hnb, tuttePoly_eq_delete_of_not_isCentral he]

/-! ### 4. Pointed Matroid Coning Formula -/

/-- Pointed-matroid coning identity: whenever `N` cones `S` via `f : α ↪ S.E → N.E \ {p}`,
`χ_N(t) = (t - 1) χ_S(t)`. -/
theorem charPoly_eq_X_sub_one_mul_of_pointed {β : Type*} (N : Matroid β) [N.Finite] (p : β)
    (f : α → β) (hfinj : Set.InjOn f S.E) (hp_mem : p ∈ N.E) (hp_nl : ¬ N.IsLoop p)
    (hp_not : p ∉ f '' S.E) (hE : N.E = insert p (f '' S.E))
    (hcent : ∀ ⦃X : Set α⦄, X ⊆ S.E → (S.IsCentral X ↔ p ∉ N.closure (f '' X)))
    (hrk : ∀ ⦃X : Set α⦄, S.IsCentral X → S.rk X = N.rk (f '' X)) :
    N.charPoly = (Polynomial.X - 1) * S.charPoly := by
  have hrk_ins : ∀ ⦃X : Set α⦄, S.IsCentral X → N.rk (insert p (f '' X)) = N.rk (f '' X) + 1 :=
    fun X hX ↦ by
      have := (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set _) hp_mem).not.mp
        ((hcent (S.central_subset_ground hX)).mp hX)
      have := N.rk_mono (subset_insert p (f '' X))
      have := N.rk_insert_le (N.isRkFinite_set (f '' X)) p; omega
  have himg : ∀ T ⊆ f '' S.E, f '' (S.E ∩ f ⁻¹' T) = T := fun T hT ↦ by
    ext y; refine ⟨fun ⟨_, ⟨_, hy⟩, hyy⟩ ↦ hyy ▸ hy, fun hy ↦ ?_⟩
    obtain ⟨x, hxE, hxy⟩ := hT hy; exact ⟨x, ⟨hxE, mem_preimage.mpr (hxy.symm ▸ hy)⟩, hxy⟩
  have hrank : N.rank = S.rank + 1 := by
    obtain ⟨X, hX, hXrk⟩ := S.exists_central_rk_eq_rank
    have := (hXrk ▸ hrk hX ▸ hrk_ins hX) ▸ N.rk_le_rank (insert p (f '' X))
    obtain ⟨B, hB, hpB⟩ := (isNonloop_of_not_isLoop hp_mem hp_nl).exists_mem_isBase
    let X₀ : Set α := S.E ∩ f ⁻¹' (B \ {p})
    have hfX₀ : f '' X₀ = B \ {p} :=
      himg _ fun _ hy ↦ (hE ▸ hB.subset_ground hy.1).resolve_left hy.2
    have hX₀C : S.IsCentral X₀ := (hcent inter_subset_left).mpr <| by
      rw [hfX₀]; exact hB.indep.notMem_closure_sdiff_of_mem hpB
    have h2 := S.rk_le_rank hX₀C
    rw [hrk hX₀C, hfX₀, (hB.indep.subset sdiff_subset).rk_eq_ncard] at h2
    have := ncard_sdiff_singleton_add_one hpB hB.indep.finite; rw [hB.ncard_eq_rank] at this
    omega
  rw [matroid_charPoly_eq_finsum_powerset, charPoly_eq_finsum_central,
    finsum_mem_powerset_sdiff_elem N.ground_finite hp_mem,
    ← finsum_mem_add_distrib N.ground_finite.sdiff.powerset,
    show N.E \ {p} = f '' S.E by rw [hE, insert_sdiff_self_of_notMem hp_not]]
  have hbij : BijOn (fun X ↦ f '' X) (𝒫 S.E) (𝒫 (f '' S.E)) :=
    ⟨fun _ hX ↦ image_mono hX, fun _ h₁ _ h₂ heq ↦ (hfinj.image_eq_image_iff h₁ h₂).mp heq,
      fun T hT ↦ ⟨S.E ∩ f ⁻¹' T, inter_subset_left, himg T hT⟩⟩
  rw [← finsum_mem_eq_of_bijOn (fun X ↦ f '' X) hbij (fun _ _ ↦ rfl),
    ← finsum_mem_add_sdiff (s := {X : Set α | S.IsCentral X})
      (fun _ hX ↦ S.central_subset_ground hX) S.ground_finite.powerset]
  have hzero : ∑ᶠ X ∈ 𝒫 S.E \ {X : Set α | S.IsCentral X},
      ((-1 : Polynomial ℤ) ^ (f '' X).ncard * Polynomial.X ^ N.corank (f '' X) +
        (-1 : Polynomial ℤ) ^ (insert p (f '' X)).ncard *
          Polynomial.X ^ N.corank (insert p (f '' X))) = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun X ⟨hXE, hXnC⟩ ↦ by
      have hrk_eq := (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set _) hp_mem).mp
        (by_contra fun hnot ↦ hXnC ((hcent hXE).mpr hnot))
      have hcor : N.corank (insert p (f '' X)) = N.corank (f '' X) := by
        have := N.rk_add_corank (f '' X); have := N.rk_add_corank (insert p (f '' X)); omega
      rw [ncard_insert_of_notMem (fun h ↦ hp_not (image_mono hXE h))
        ((S.ground_finite.subset hXE).image f), hcor, pow_succ]; ring
  rw [hzero, add_zero, mul_finsum_mem]
  refine finsum_mem_congr rfl fun X hX ↦ ?_
  have hXE := S.central_subset_ground hX
  have h1 := N.rk_add_corank (f '' X); have h2 := N.rk_add_corank (insert p (f '' X))
  have := S.rk_le_rank hX; rw [← hrk hX] at h1; rw [hrk_ins hX, ← hrk hX] at h2
  rw [ncard_insert_of_notMem (fun h ↦ hp_not (image_mono hXE h)) ((S.central_finite hX).image f),
    (hfinj.mono hXE).ncard_image, show N.corank (f '' X) = (S.rank - S.rk X) + 1 by omega,
    show N.corank (insert p (f '' X)) = S.rank - S.rk X by omega, pow_succ, pow_succ]; ring

/-- The characteristic polynomial of the pointed matroid lift satisfies
`χ_{M_+(S)}(t) = (t - 1) χ_S(t)`. -/
theorem pointedMatroid_charPoly (S : SetSemimatroid α) :
    S.pointedMatroid.charPoly = (Polynomial.X - 1) * S.charPoly :=
  S.charPoly_eq_X_sub_one_mul_of_pointed S.pointedMatroid none Option.some
    (Option.some_injective α).injOn (by simp [pointedMatroid_ground])
    S.pointedMatroid_not_isLoop_none (by simp) S.pointedMatroid_ground
    (fun X hXE ↦ by rw [isCentral_iff_not_mem_pointedMatroid_closure, and_iff_right hXE])
    fun X hX ↦ (S.pointedMatroid_rk_some_of_central hX).symm

end Matroid.SetSemimatroid
