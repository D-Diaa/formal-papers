module

public import PaperLib.AlgebraicGeometry.QuantumFlag.ParabolicAffineWeyl

/-!
# Alcove Separation Floor-Sum Formulas and Parabolic Dimension-Zero Characterization

Let `P : RootPairing ι R M N` be a finite reduced crystallographic irreducible root pairing over a
linearly ordered field `R` equipped with a `FloorRing R` structure and base `b : P.Base`, open
fundamental alcove `RootPairing.fundamentalAlcove P b`, finite Weyl group `P.weylGroup`, coroot
lattice `P.corootSpan ℤ`, and affine Weyl group `P.affineWeylGroup` endowed with the Coxeter system
`RootPairing.AffineCoxeter.affineCoxeterSystem P b`.

Building on `PaperLib.AlgebraicGeometry.QuantumFlag.ParabolicAffineWeyl`, this module proves the
alcove and parabolic inversion floor-sum formulas and the parabolic dimension-zero combinatorial
characterization:

1. **Parabolic coweight evaluation and parabolic inversion floor-sum formula**:
   positivity of unipotent radical roots on parabolic coweights, the root-set identity
   `{α | α(v(b_J)) < 0} = -v(R⁺ \ R_J⁺)`, positivity preservation of `b.leviPosRoots J` under
   minimal left-coset representatives `v ∈ W / W_J`, and the floor-sum formula
   `ℓ(v) = -∑_{α : α(v(b_J)) < 0} ⌊-α(a)⌋`.
2. **Alcove separation floor-sum formula for `u = w t_λ ∈ W_af⁻`**:
   for any `a ∈ fundamentalAlcove P b`,
   `ℓ(w t_λ) = ∑_{α : 0 < α(w(λ) - a)} ⌊α(w(λ) - a)⌋`.
3. **Parabolic dimension-zero combinatorial characterization**:
   the sign indicators `RootPairing.Base.parabolicSignA` and `RootPairing.Base.parabolicSignB`,
   the parabolic degree defect `RootPairing.AffineCoxeter.parabolicDegreeDefect`, its exact
   decomposition as a sum over `{α | 0 < α(w(λ) - a)}` of non-negative root summands
   `(1 - A(α, v)) * ⌊α(w(λ) - a)⌋ + B(α, v)`, non-negativity of the defect, and the vanishing
   equivalence `parabolicDegreeDefect P b b_J w v lam = 0 ↔ w⁻¹ * v ∈ W_J ∧ (w, λ) ∈ (W^J)_af`
   together with coset uniqueness and `Q^∨ / Q_J^∨` congruence.
4. **Concrete `A₂` floor-sum and dimension-zero sharpness witnesses**:
   explicit non-trivial `(w, λ) = (s_{α₀}, -α₀^∨)` with `w t_λ ∈ W_af⁻`, zero-defect verification at
   `v = 1` for `J = {α₀}`, and strictly positive defect when either `v ∉ w W_J` or
   `(w, λ) ∉ (W^J)_af`.

## Main declarations

- `RootPairing.Base.parabolicSignA`, `RootPairing.Base.parabolicSignB`,
  `RootPairing.Base.negEvalSet_coweightAct_eq`,
  `RootPairing.Base.mapsTo_leviPosRoots_posRoots_of_isMinimalCosetRep`,
  `RootPairing.Base.length_eq_neg_sum_floor_neg_of_isMinimalCosetRep`.
- `RootPairing.AffineCoxeter.intCast_length_weylPointTrans_eq_sum_floor`,
  `RootPairing.AffineCoxeter.intRootEval`,
  `RootPairing.AffineCoxeter.parabolicDegreeDefect`,
  `RootPairing.AffineCoxeter.parabolicDegreeDefectSummand`,
  `RootPairing.AffineCoxeter.parabolicDegreeDefect_eq_sum`,
  `RootPairing.AffineCoxeter.parabolicDegreeDefect_summand_nonneg`,
  `RootPairing.AffineCoxeter.parabolicDegreeDefect_nonneg`,
  `RootPairing.AffineCoxeter.parabolicDegreeDefect_eq_zero_iff`,
  `RootPairing.AffineCoxeter.eq_and_sub_mem_leviCorootSpan_of_parabolicDegreeDefect_eq_zero`.
- `RootPairing.AffineCoxeter.a2_alcoveFloorSum_dimensionZero_witness`.
-/

public section

open Function Set Submodule TauCeti

namespace RootPairing

/-! ### 1. Parabolic sign indicators and inversion floor-sum formula for `v ∈ W / W_J` -/

namespace Base

section SignIndicators

variable {ι K M' N' : Type*} [CommRing K] [LinearOrder K]
  [AddCommGroup M'] [Module K M'] [AddCommGroup N'] [Module K N']

/-- Sign indicator `A(α, v) ∈ {-1, 0, 1}` of `α(v(b_J))`: `-1` if `α(v(b_J)) > 0`, `0` if
`α(v(b_J)) = 0`, and `1` if `α(v(b_J)) < 0`. -/
noncomputable def parabolicSignA (P' : RootPairing ι K M' N') (b_J : N') (α : ι)
    (v : P'.weylGroup) : ℤ :=
  if 0 < P'.root' α (P'.coweightAct v b_J) then -1
  else if P'.root' α (P'.coweightAct v b_J) = 0 then 0
  else 1

theorem parabolicSignA_def (P' : RootPairing ι K M' N') (b_J : N') (α : ι) (v : P'.weylGroup) :
    parabolicSignA P' b_J α v =
      if 0 < P'.root' α (P'.coweightAct v b_J) then -1
      else if P'.root' α (P'.coweightAct v b_J) = 0 then 0
      else 1 := (rfl)

/-- Sign indicator `B(α, v) ∈ {0, 1}` of `α(v(b_J))`: `1` if `α(v(b_J)) > 0` and `0` if
`α(v(b_J)) ≤ 0`. -/
noncomputable def parabolicSignB (P' : RootPairing ι K M' N') (b_J : N') (α : ι)
    (v : P'.weylGroup) : ℤ :=
  if 0 < P'.root' α (P'.coweightAct v b_J) then 1 else 0

theorem parabolicSignB_def (P' : RootPairing ι K M' N') (b_J : N') (α : ι) (v : P'.weylGroup) :
    parabolicSignB P' b_J α v =
      if 0 < P'.root' α (P'.coweightAct v b_J) then 1 else 0 := (rfl)

end SignIndicators

section ParabolicInversionFloorSum

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- Every positive root `γ ∈ b.unipotentRadicalRoots J` evaluates strictly positively on any
parabolic coweight `b_J` for `J`. -/
theorem root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight {J : Set b.support}
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J) {γ : ι}
    (hγ : γ ∈ b.unipotentRadicalRoots J) : 0 < P.root' γ b_J := by
  obtain ⟨hpos, hnotlevi⟩ := b.mem_unipotentRadicalRoots.mp hγ
  obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b γ).mpr hpos)
  have hex : ∃ k, ∃ hk : k ∈ b.support, (⟨k, hk⟩ : b.support) ∉ J ∧ f k ≠ 0 := by
    by_contra! H
    refine hnotlevi (P.mem_leviSet_iff.mpr ?_)
    rw [hf]; refine sum_mem fun k hk ↦ ?_
    by_cases hkJ : (⟨k, hk⟩ : b.support) ∈ J
    · have hk_gen : P.root k ∈ P.root '' (Subtype.val '' J) :=
        Exists.intro k ⟨⟨⟨k, hk⟩, hkJ, rfl⟩, rfl⟩
      exact nsmul_mem (subset_span hk_gen) (f k)
    · simp [H k hk hkJ]
  rcases hex with ⟨k, hk, hkJ, hfk⟩
  have heval : P.root' γ b_J = ∑ s ∈ b.support, f s • P.root' s b_J := by
    change P.toPerfPair (P.root γ) b_J = _
    rw [hf, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_nsmul, LinearMap.smul_apply]; rfl
  rw [heval]
  obtain ⟨hbJ1, hbJ2⟩ := b.isParabolicCoweight_iff J b_J |>.mp hbJ
  have hk_pos : 0 < f k • P.root' k b_J := nsmul_pos (hbJ2 ⟨k, hk⟩ hkJ) hfk
  have hk_fin : k ∈ (b.support : Finset ι) := hk
  exact Finset.sum_pos' (fun s hs ↦ by
      have hs' : s ∈ b.support := hs
      by_cases hsJ : (⟨s, hs'⟩ : b.support) ∈ J
      · simp [hbJ1 ⟨s, hs'⟩ hsJ]
      · exact nsmul_nonneg (hbJ2 ⟨s, hs'⟩ hsJ).le _)
    ⟨k, hk_fin, hk_pos⟩

/-- For a parabolic coweight `b_J`, `α(b_J) = 0` iff `α` belongs to the Levi subsystem generated
by `J`. -/
theorem root'_eq_zero_iff_mem_leviSet_of_isParabolicCoweight {J : Set b.support} {b_J : N}
    (hbJ : b.IsParabolicCoweight J b_J) (γ : ι) :
    P.root' γ b_J = 0 ↔ γ ∈ P.leviSet (Subtype.val '' J) := by
  let := P.indexNeg
  refine ⟨fun h0 ↦ ?_, b.root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight hbJ⟩
  by_contra hnot
  by_cases hpos : b.IsPos γ
  · exact (b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ
      (b.mem_unipotentRadicalRoots.mpr ⟨hpos, hnot⟩)).ne' h0
  · have hneg_pos : b.IsPos (-γ) := (Base.IsPos.neg_iff_not b γ).mpr hpos
    have hneg_not : -γ ∉ P.leviSet (Subtype.val '' J) := fun hm ↦
      hnot (by simpa using (P.isSymmetricSet_iff.mp (P.isSymmetricSet_leviSet _)) hm)
    have hp := b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ
      (b.mem_unipotentRadicalRoots.mpr ⟨hneg_pos, hneg_not⟩)
    have hneg_eval : P.root' (-γ) b_J = -P.root' γ b_J := by
      change P.root' (P.reflectionPerm γ γ) b_J = -P.root' γ b_J; simp
    rw [hneg_eval, h0, neg_zero] at hp
    exact lt_irrefl 0 hp

/-- For a parabolic coweight `b_J`, `0 < γ(b_J)` iff `γ ∈ b.unipotentRadicalRoots J`. -/
theorem root'_pos_iff_mem_unipotentRadicalRoots_of_isParabolicCoweight {J : Set b.support}
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J) (γ : ι) :
    0 < P.root' γ b_J ↔ γ ∈ b.unipotentRadicalRoots J := by
  let := P.indexNeg
  refine ⟨fun hpos_eval ↦ ?_, b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ⟩
  have hnot_levi : γ ∉ P.leviSet (Subtype.val '' J) := fun hm ↦
    hpos_eval.ne' (b.root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight hbJ hm)
  refine b.mem_unipotentRadicalRoots.mpr ⟨?_, hnot_levi⟩
  by_contra hnot_pos
  have hneg_pos : b.IsPos (-γ) := (Base.IsPos.neg_iff_not b γ).mpr hnot_pos
  have hneg_not : -γ ∉ P.leviSet (Subtype.val '' J) := fun hm ↦
    hnot_levi (by simpa using (P.isSymmetricSet_iff.mp (P.isSymmetricSet_leviSet _)) hm)
  have hp := b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ
    (b.mem_unipotentRadicalRoots.mpr ⟨hneg_pos, hneg_not⟩)
  have hneg_eval : P.root' (-γ) b_J = -P.root' γ b_J := by
    change P.root' (P.reflectionPerm γ γ) b_J = -P.root' γ b_J; simp
  linarith

/-- Root-set identity for parabolic coweight evaluations: for any `v ∈ W` and parabolic coweight
`b_J`, `{α | α(v(b_J)) < 0} = -v(R⁺ \ R_J⁺)`. -/
theorem negEvalSet_coweightAct_eq {J : Set b.support} {b_J : N}
    (hbJ : b.IsParabolicCoweight J b_J) (v : P.weylGroup) :
    {α : ι | P.root' α (P.coweightAct v b_J) < 0} =
      (fun γ ↦ P.reflectionPerm (P.weylGroupToPerm v γ) (P.weylGroupToPerm v γ)) ''
        b.unipotentRadicalRoots J := by
  let := P.indexNeg
  ext α
  simp only [Set.mem_ofPred_eq, mem_image]
  constructor
  · intro hlt
    rw [P.root'_coweightAct] at hlt
    have hpos_neg : 0 < P.root' (P.reflectionPerm (P.weylGroupToPerm v⁻¹ α)
        (P.weylGroupToPerm v⁻¹ α)) b_J := by
      rw [P.root'_reflectionPerm_self, LinearMap.neg_apply]; linarith
    have hmem := (b.root'_pos_iff_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ _).mp
      hpos_neg
    refine ⟨P.reflectionPerm (P.weylGroupToPerm v⁻¹ α) (P.weylGroupToPerm v⁻¹ α), hmem, ?_⟩
    change -(P.weylGroupToPerm v (-(P.weylGroupToPerm v⁻¹ α))) = α
    rw [P.weylGroupToPerm_neg, neg_neg, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · rintro ⟨γ, hγ, rfl⟩
    rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, P.root'_weylGroupToPerm_coweightAct]
    linarith [b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ hγ]

/-- Every minimal left-coset representative `v ∈ W / W_J`
(`(weylCoxeterSystem P b).IsMinimalCosetRep J v`) maps `b.leviPosRoots J` into
`TauCeti.posRoots P b`. -/
theorem mapsTo_leviPosRoots_posRoots_of_isMinimalCosetRep [Finite ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] {J : Set b.support}
    {v : P.weylGroup} (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v) :
    MapsTo (P.weylGroupToPerm v) (b.leviPosRoots J) (posRoots P b) := by
  have hv_right : b.IsMinimalRightCosetRep J v⁻¹ :=
    b.isMinimalRightCosetRep_iff_isMinimalCosetRep_inv.mpr (by simpa using hv)
  have hv_simple : ∀ j ∈ J, P.weylGroupToPerm v j.1 ∈ posRoots P b :=
    fun j hj ↦ by simpa using (b.isMinimalRightCosetRep_iff_pos.mp hv_right) j hj
  intro β hβ
  obtain ⟨hβpos, hβlevi⟩ := b.mem_leviPosRoots.mp hβ
  obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b β).mpr hβpos)
  obtain ⟨y, hy⟩ := Base.exists_isParabolicCoweight b J
  obtain ⟨hy1, hy2⟩ := b.isParabolicCoweight_iff J y |>.mp hy
  have hf_supp : ∀ s : ι, (hs : s ∈ b.support) → f s ≠ 0 → (⟨s, hs⟩ : b.support) ∈ J := by
    intro s hs hfs
    by_contra hsJ
    have h0 : P.root' β y = 0 := b.root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight hy hβlevi
    have heval : P.root' β y = ∑ t ∈ b.support, f t • P.root' t y := by
      change P.toPerfPair (P.root β) y = _
      rw [hf, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_nsmul, LinearMap.smul_apply]; rfl
    rw [heval] at h0
    have hs_pos : 0 < f s • P.root' s y := nsmul_pos (hy2 ⟨s, hs⟩ hsJ) hfs
    have hs_fin : s ∈ (b.support : Finset ι) := hs
    exact (Finset.sum_pos' (fun t ht ↦ by
        have ht' : t ∈ b.support := ht
        by_cases htJ : (⟨t, ht'⟩ : b.support) ∈ J
        · simp [hy1 ⟨t, ht'⟩ htJ]
        · exact nsmul_nonneg (hy2 ⟨t, ht'⟩ htJ).le _)
      ⟨s, hs_fin, hs_pos⟩).ne' h0
  obtain ⟨a, ha⟩ := fundamentalAlcove_nonempty b
  obtain ⟨ha1, _⟩ := (P.mem_fundamentalAlcove b).mp ha
  rw [mem_posRoots]
  by_contra hnotpos
  have hneg : P.root' (P.weylGroupToPerm v β) a < 0 := root'_neg_of_not_isPos ha1 hnotpos
  have hexp : P.root' (P.weylGroupToPerm v β) a =
      ∑ s ∈ b.support, f s • P.root' (P.weylGroupToPerm v s) a := by
    change P.toPerfPair (P.root (P.weylGroupToPerm v β)) a = _
    rw [← P.weylGroup_apply_root, hf, Finset.smul_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [smul_comm, P.weylGroup_apply_root, map_nsmul, LinearMap.smul_apply]; rfl
  rw [hexp] at hneg
  have hnonneg : 0 ≤ ∑ s ∈ b.support, f s • P.root' (P.weylGroupToPerm v s) a := by
    refine Finset.sum_nonneg fun s hs ↦ ?_
    by_cases hfs : f s = 0
    · simp [hfs]
    · have hsJ : (⟨s, hs⟩ : b.support) ∈ J := hf_supp s hs hfs
      have hpos_vs : P.weylGroupToPerm v s ∈ posRoots P b := hv_simple ⟨s, hs⟩ hsJ
      exact nsmul_nonneg (root'_pos_of_isPos ha1 ((mem_posRoots P b _).mp hpos_vs)).le _
  linarith

/-- For any minimal left-coset representative `v ∈ W / W_J`, `inversions P b v` is contained in
`b.unipotentRadicalRoots J`. -/
theorem inversions_subset_unipotentRadicalRoots_of_isMinimalCosetRep [Finite ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] {J : Set b.support}
    {v : P.weylGroup} (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v) :
    inversions P b v ⊆ b.unipotentRadicalRoots J := fun γ hγ ↦ by
  obtain ⟨hpos, hnot⟩ := (mem_inversions P b v γ).mp hγ
  refine b.mem_unipotentRadicalRoots.mpr ⟨hpos, fun hlevi ↦ hnot ?_⟩
  exact (mem_posRoots P b _).mp
    (b.mapsTo_leviPosRoots_posRoots_of_isMinimalCosetRep hv (b.mem_leviPosRoots.mpr ⟨hpos, hlevi⟩))

/-- Parabolic inversion floor-sum formula: for any minimal coset representative `v ∈ W / W_J`,
`a ∈ fundamentalAlcove P b`, and parabolic coweight `b_J`,
`ℓ(v) = -∑_{α : α(v(b_J)) < 0} ⌊-α(a)⌋`. -/
theorem length_eq_neg_sum_floor_neg_of_isMinimalCosetRep [FloorRing R] [Fintype ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {J : Set b.support} {v : P.weylGroup}
    (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v)
    {a : N} (ha : a ∈ fundamentalAlcove P b)
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J) :
    ((weylCoxeterSystem P b).length v : ℤ) =
      -∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, ⌊-P.root' α a⌋ := by
  classical
  let := P.indexNeg
  set e : ι → ι := fun γ ↦ P.reflectionPerm (P.weylGroupToPerm v γ) (P.weylGroupToPerm v γ)
  have he_inj : Injective e := fun γ₁ γ₂ h ↦ by
    change -(P.weylGroupToPerm v γ₁) = -(P.weylGroupToPerm v γ₂) at h
    exact (P.weylGroupToPerm v).injective (neg_inj.mp h)
  have hfilter : (Finset.univ.filter fun α : ι ↦ P.root' α (P.coweightAct v b_J) < 0) =
      (b.unipotentRadicalRootsFinset J).image e := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      b.mem_unipotentRadicalRootsFinset]
    exact Set.ext_iff.mp (b.negEvalSet_coweightAct_eq hbJ v) α
  rw [hfilter, Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ he_inj h)]
  obtain ⟨ha1, _⟩ := (P.mem_fundamentalAlcove b).mp ha
  have hterm : ∀ γ ∈ b.unipotentRadicalRootsFinset J,
      ⌊-P.root' (e γ) a⌋ = if γ ∈ inversions P b v then (-1 : ℤ) else 0 := by
    intro γ hγmem
    have heval : -P.root' (e γ) a = P.root' (P.weylGroupToPerm v γ) a := by
      dsimp [e]; rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, neg_neg]
    rw [heval]
    split_ifs with hinv
    · have hnotpos : ¬ b.IsPos (P.weylGroupToPerm v γ) := ((mem_inversions P b v γ).mp hinv).2
      have hhi : P.root' (P.weylGroupToPerm v γ) a < 0 := root'_neg_of_not_isPos ha1 hnotpos
      have hlo : -1 < P.root' (P.weylGroupToPerm v γ) a :=
        neg_one_lt_root'_of_mem_fundamentalAlcove ha _
      exact Int.floor_eq_iff.mpr ⟨by simpa using hlo.le, by simpa using hhi⟩
    · have hγpos : b.IsPos γ :=
        (b.mem_unipotentRadicalRoots.mp ((b.mem_unipotentRadicalRootsFinset J γ).mp hγmem)).1
      have hvpos : b.IsPos (P.weylGroupToPerm v γ) := by
        by_contra hn; exact hinv ((mem_inversions P b v γ).mpr ⟨hγpos, hn⟩)
      obtain ⟨hlo, hhi⟩ := (mem_fundamentalAlcove_iff_forall_isPos.mp ha) _ hvpos
      exact Int.floor_eq_iff.mpr ⟨by simpa using hlo.le, by simpa using hhi⟩
  rw [Finset.sum_congr rfl hterm]
  have hsub : (Finset.univ.filter (· ∈ inversions P b v)) ⊆ b.unipotentRadicalRootsFinset J := by
    intro γ hγ; rw [Finset.mem_filter] at hγ
    exact (b.mem_unipotentRadicalRootsFinset J γ).mpr
      (b.inversions_subset_unipotentRadicalRoots_of_isMinimalCosetRep hv hγ.2)
  have hfin_eq : (b.unipotentRadicalRootsFinset J).filter (· ∈ inversions P b v) =
      Finset.univ.filter (· ∈ inversions P b v) := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h ↦ hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, h⟩)
  have hsum_inv :
      (∑ γ ∈ b.unipotentRadicalRootsFinset J,
          if γ ∈ inversions P b v then (-1 : ℤ) else 0) =
        -((Finset.univ.filter (· ∈ inversions P b v)).card : ℤ) := by
    rw [← Finset.sum_filter, hfin_eq, Finset.sum_const, smul_neg, nsmul_one]
  set F : Finset ι := Finset.univ.filter (· ∈ inversions P b v)
  have hset_eq : (F : Set ι) = inversions P b v := by ext γ; simp [F]
  have hcard : (inversions P b v).ncard = F.card := by
    rw [← hset_eq]; exact Set.ncard_coe_finset F
  rw [hsum_inv, neg_neg, length_weylCoxeterSystem_eq, hcard]

end ParabolicInversionFloorSum

end Base

/-! ### 2. Alcove floor-sum formula for `u = w t_λ ∈ W_af⁻` and parabolic dimension-zero theorem -/

namespace AffineCoxeter

section AlcoveFloorSumAndDimZero

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (b : P.Base) [Fintype ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- Alcove separation floor-sum formula: for `u = w t_λ ∈ W_af⁻` and any
`a ∈ fundamentalAlcove P b`, `ℓ(w t_λ) = ∑_{α : 0 < α(w(λ) - a)} ⌊α(w(λ) - a)⌋`. -/
theorem intCast_length_weylPointTrans_eq_sum_floor {w : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    {a : N} (ha : a ∈ fundamentalAlcove P b) :
    ((affineCoxeterSystem P b).length (P.weylPointTrans w lam) : ℤ) =
      ∑ α : ι with 0 < P.root' α (P.coweightAct w lam.1 - a),
        ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ := by
  classical
  set a₀ := alcoveBasepoint P b
  have ha₀ : a₀ ∈ fundamentalAlcove P b := alcoveBasepoint_mem P b
  have hfloor_eq : ∀ α : ι,
      ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = ⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋ := by
    intro α
    obtain ⟨m, hm⟩ := P.root'_apply_apply_mem_of_mem_span ℤ
      (P.coweightAct_mem_corootSpan w lam.2) α
    have hm' : P.root' α (P.coweightAct w lam.1) = (m : R) := by simpa using hm.symm
    obtain ⟨n, hn⟩ := exists_intCast_lt_root'_lt (P := P) (b := b) α
    obtain ⟨ha_lo, ha_hi⟩ := hn a ha
    obtain ⟨ha0_lo, ha0_hi⟩ := hn a₀ ha₀
    have hf1 : ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = m - n - 1 := by
      rw [map_sub, hm']
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hf2 : ⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋ = m - n - 1 := by
      rw [map_sub, hm']
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    exact hf1.trans hf2.symm
  have hpos_eq : ∀ α : ι,
      (0 < P.root' α (P.coweightAct w lam.1 - a)) ↔
        (0 < P.root' α (P.coweightAct w lam.1 - a₀)) := fun α ↦
    (Set.ext_iff.mp (posEvalSet_weylPointTrans_eq P b hu ha) α).trans
      (Set.ext_iff.mp (posEvalSet_weylPointTrans_eq P b hu ha₀) α).symm
  have hfilter_eq :
      (Finset.univ.filter fun α : ι ↦ 0 < P.root' α (P.coweightAct w lam.1 - a)) =
      (Finset.univ.filter fun α : ι ↦ 0 < P.root' α (P.coweightAct w lam.1 - a₀)) := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos_eq α
  rw [hfilter_eq, Finset.sum_congr rfl fun α _ ↦ hfloor_eq α]
  let := P.indexNeg
  rw [← CoxeterSystem.length_inv, length_affineCoxeterSystem, alcoveLength_def]
  set y := ((P.weylPointTrans w lam)⁻¹ : P.affineWeylGroup).1 a₀
  have hdom : y ∈ openDominantChamber P.flip b.flip :=
    (isGrassmannianCosetRep_iff_inv_apply_mem_openDominantChamber P b _ ha₀).mp hu
  have hy_eq : y = P.coweightAct w⁻¹ (a₀ - P.coweightAct w lam.1) :=
    P.weylPointTrans_inv_apply_eq_sub w lam a₀
  set e : ι → ι := fun α ↦ P.weylGroupToPerm w⁻¹ α
  have he_inj : Injective e := (P.weylGroupToPerm w⁻¹).injective
  set Fset : Finset ι :=
    Finset.univ.filter fun α : ι ↦ 0 < P.root' α (P.coweightAct w lam.1 - a₀)
  let fiber : ι → Finset (ι × ℤ) := fun α ↦
    (Finset.Icc (-⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋) (-1)).image (fun k ↦ (e α, k))
  set Sfin : Finset (ι × ℤ) := Fset.biUnion fiber
  have hS_eq : (Sfin : Set (ι × ℤ)) = affineSepSet P b y := by
    ext ⟨j, k⟩
    simp only [Sfin, fiber, Fset, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc, mem_affineSepSet_iff_lt_lt]
    constructor
    · rintro ⟨α, hα_pos, k', ⟨hk'_lo, hk'_hi⟩, hpair⟩
      obtain ⟨hj_eq, hk_eq⟩ := Prod.mk.inj hpair
      subst hk_eq
      obtain ⟨β, hβ_pos, hα_eq⟩ := (posEvalSet_weylPointTrans_eq P b hu ha₀).subset hα_pos
      have hj_beta : j = -β := by
        rw [← hj_eq]; dsimp [e]; rw [← hα_eq]
        change P.weylGroupToPerm w⁻¹ (-(P.weylGroupToPerm w β)) = -β
        rw [P.weylGroupToPerm_neg, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      have hj_notpos : ¬ b.IsPos j := by
        rw [hj_beta, Base.IsPos.neg_iff_not, not_not]; exact (mem_posRoots P b β).mp hβ_pos
      have ha0_neg1 : -1 < P.root' j a₀ := neg_one_lt_root'_of_mem_fundamentalAlcove ha₀ j
      have hk_a0 : (k' : R) < P.root' j a₀ := by
        have hk'_le : (k' : R) ≤ -1 := by exact_mod_cast hk'_hi
        linarith
      have hy_j : P.root' j y = -P.root' α (P.coweightAct w lam.1 - a₀) := by
        rw [hy_eq, ← hj_eq]
        change
          P.root' (P.weylGroupToPerm w⁻¹ α) (P.coweightAct w⁻¹ (a₀ - P.coweightAct w lam.1)) =
            -P.root' α (P.coweightAct w lam.1 - a₀)
        rw [P.root'_weylGroupToPerm_coweightAct, map_sub, map_sub]
        ring
      have hreg_α : P.root' α (P.coweightAct w lam.1 - a₀) ≠ (-k' : ℤ) := by
        have hreg := P.root'_apply_ne_intCast_of_mem_affineWeylGroup
          ((P.weylPointTrans w lam)⁻¹).2 (alcoveBasepoint_regular P b) j k'
        intro heq; apply hreg; rw [hy_j, heq, Int.cast_neg, neg_neg]
      refine ⟨hk_a0, ?_⟩
      rw [hy_j]
      have hle_fl : (-k' : ℤ) ≤ ⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋ := by omega
      have hle_R : ((-k' : ℤ) : R) ≤ P.root' α (P.coweightAct w lam.1 - a₀) :=
        Int.le_floor.mp hle_fl
      have hlt_R : ((-k' : ℤ) : R) < P.root' α (P.coweightAct w lam.1 - a₀) :=
        lt_of_le_of_ne hle_R hreg_α.symm
      push_cast at hlt_R; linarith
    · rintro ⟨hk_a0, hy_lt_k⟩
      have hj_notpos : ¬ b.IsPos j := by
        intro hj_pos
        have hj_flip : j ∈ posRoots P.flip b.flip := by
          simpa [mem_posRoots, Base.IsPos] using hj_pos
        have hy_pos : 0 < P.root' j y := coroot'_pos_of_mem_posRoots P.flip b.flip hdom hj_flip
        have ha0_lt1 : P.root' j a₀ < 1 := root'_lt_one_of_mem_fundamentalAlcove ha₀ j
        have hk_z1 : 0 < k := by exact_mod_cast (hy_pos.trans hy_lt_k)
        have hk_z2 : k < 1 := by exact_mod_cast (hk_a0.trans ha0_lt1)
        omega
      have ha0_lt0 : P.root' j a₀ < 0 :=
        root'_neg_of_not_isPos ((P.mem_fundamentalAlcove b).mp ha₀).1 hj_notpos
      have hk_hi : k ≤ -1 := Int.le_sub_one_of_lt (by exact_mod_cast (hk_a0.trans ha0_lt0))
      set α := P.weylGroupToPerm w j
      have heα : e α = j := by
        dsimp [e, α]; rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      have hy_j : P.root' j y = -P.root' α (P.coweightAct w lam.1 - a₀) := by
        rw [hy_eq, ← heα]
        change
          P.root' (P.weylGroupToPerm w⁻¹ α) (P.coweightAct w⁻¹ (a₀ - P.coweightAct w lam.1)) =
            -P.root' α (P.coweightAct w lam.1 - a₀)
        rw [P.root'_weylGroupToPerm_coweightAct, map_sub, map_sub]; ring
      have hα_pos : 0 < P.root' α (P.coweightAct w lam.1 - a₀) := by
        have hnegj_pos : -j ∈ posRoots P b :=
          (mem_posRoots P b (-j)).mpr ((Base.IsPos.neg_iff_not b j).mpr hj_notpos)
        refine (posEvalSet_weylPointTrans_eq P b hu ha₀).superset ⟨-j, hnegj_pos, ?_⟩
        change -(P.weylGroupToPerm w (-j)) = P.weylGroupToPerm w j
        rw [P.weylGroupToPerm_neg, neg_neg]
      have hk_lo : -⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋ ≤ k := by
        have h1 : ((-k : ℤ) : R) ≤ P.root' α (P.coweightAct w lam.1 - a₀) := by
          push_cast; linarith [hy_j ▸ hy_lt_k]
        have h2 : (-k : ℤ) ≤ ⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋ := Int.le_floor.mpr h1
        omega
      exact ⟨α, hα_pos, k, ⟨hk_lo, hk_hi⟩, Prod.ext heα rfl⟩
  rw [← hS_eq, Set.ncard_coe_finset]
  have hdisj : (Fset : Set ι).PairwiseDisjoint fiber := by
    intro α₁ _ α₂ _ hne
    change Disjoint (fiber α₁) (fiber α₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [fiber, Finset.mem_image] at hp₁ hp₂
    obtain ⟨k₁, _, hk₁⟩ := hp₁; obtain ⟨k₂, _, hk₂⟩ := hp₂
    exact hne (he_inj ((congrArg Prod.fst hk₁).trans (congrArg Prod.fst hk₂).symm))
  rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  dsimp only [fiber]
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Int.card_Icc]
  have hα_pos : 0 < P.root' α (P.coweightAct w lam.1 - a₀) := (Finset.mem_filter.mp hα).2
  have hfl_nonneg : 0 ≤ ⌊P.root' α (P.coweightAct w lam.1 - a₀)⌋ := Int.floor_nonneg.mpr hα_pos.le
  omega

/-- Exact integer pairing `α(w(λ)) ∈ ℤ` for `λ ∈ Q^∨`, defined via `FloorRing R`. -/
noncomputable def intRootEval (w : P.weylGroup) (lam : P.corootSpan ℤ) (α : ι) : ℤ :=
  ⌊P.root' α (P.coweightAct w lam.1)⌋

omit [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] in
theorem intRootEval_def (w : P.weylGroup) (lam : P.corootSpan ℤ) (α : ι) :
    intRootEval P w lam α = ⌊P.root' α (P.coweightAct w lam.1)⌋ := (rfl)

omit [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
@[simp] theorem intCast_intRootEval (w : P.weylGroup) (lam : P.corootSpan ℤ) (α : ι) :
    (intRootEval P w lam α : R) = P.root' α (P.coweightAct w lam.1) := by
  obtain ⟨m, hm⟩ := P.root'_apply_apply_mem_of_mem_span ℤ
    (P.coweightAct_mem_corootSpan w lam.2) α
  have hm' : P.root' α (P.coweightAct w lam.1) = (m : R) := by simpa using hm.symm
  rw [intRootEval, hm', Int.floor_intCast]

/-- The **parabolic degree defect**
`ℓ(w t_λ) + ℓ(v) - ∑_{α : α(v(b_J)) < 0} α(w(λ))`. -/
noncomputable def parabolicDegreeDefect (b_J : N) (w v : P.weylGroup) (lam : P.corootSpan ℤ) : ℤ :=
  ((affineCoxeterSystem P b).length (P.weylPointTrans w lam) : ℤ) +
    ((weylCoxeterSystem P b).length v : ℤ) -
    ∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, intRootEval P w lam α

theorem parabolicDegreeDefect_def (b_J : N) (w v : P.weylGroup) (lam : P.corootSpan ℤ) :
    parabolicDegreeDefect P b b_J w v lam =
      ((affineCoxeterSystem P b).length (P.weylPointTrans w lam) : ℤ) +
        ((weylCoxeterSystem P b).length v : ℤ) -
        ∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, intRootEval P w lam α := (rfl)

/-- The non-negative root summand `(1 - A(α, v)) * ⌊α(w(λ) - a)⌋ + B(α, v)` on
`0 < α(w(λ) - a)`. -/
noncomputable def parabolicDegreeDefectSummand (a b_J : N) (w v : P.weylGroup)
    (lam : P.corootSpan ℤ) (α : ι) : ℤ :=
  (1 - Base.parabolicSignA P b_J α v) * ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ +
    Base.parabolicSignB P b_J α v

omit [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] in
theorem parabolicDegreeDefectSummand_def (a b_J : N) (w v : P.weylGroup)
    (lam : P.corootSpan ℤ) (α : ι) :
    parabolicDegreeDefectSummand P a b_J w v lam α =
      (1 - Base.parabolicSignA P b_J α v) * ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ +
        Base.parabolicSignB P b_J α v := (rfl)

/-- Exact root-summand decomposition of `parabolicDegreeDefect`: for `w t_λ ∈ W_af⁻`,
`v ∈ W / W_J`, `a ∈ fundamentalAlcove P b`, and parabolic coweight `b_J`,
`ℓ(w t_λ) + ℓ(v) - ∑_{α(v(b_J)) < 0} α(w(λ))` equals
`∑_{α : 0 < α(w(λ) - a)} ((1 - A(α, v)) * ⌊α(w(λ) - a)⌋ + B(α, v))`. -/
theorem parabolicDegreeDefect_eq_sum {J : Set b.support}
    {w v : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v)
    {a : N} (ha : a ∈ fundamentalAlcove P b)
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J) :
    parabolicDegreeDefect P b b_J w v lam =
      ∑ α : ι with 0 < P.root' α (P.coweightAct w lam.1 - a),
        parabolicDegreeDefectSummand P a b_J w v lam α := by
  classical
  let := P.indexNeg
  rw [parabolicDegreeDefect_def, intCast_length_weylPointTrans_eq_sum_floor P b hu ha,
    b.length_eq_neg_sum_floor_neg_of_isMinimalCosetRep hv ha hbJ]
  have hfl_add : ∀ α : ι,
      ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = intRootEval P w lam α + ⌊-P.root' α a⌋ := by
    intro α
    have heq : P.root' α (P.coweightAct w lam.1 - a) =
        -P.root' α a + (intRootEval P w lam α : R) := by
      rw [intCast_intRootEval, map_sub]; ring
    rw [heq, Int.floor_add_intCast]; ring
  set Wneg : Finset ι :=
    Finset.univ.filter fun α : ι ↦ 0 < P.root' α (P.coweightAct w lam.1 - a)
  have hWneg_mem : ∀ α : ι, α ∈ Wneg ↔
      ∃ β ∈ posRoots P b, -(P.weylGroupToPerm w β) = α := by
    intro α
    simp only [Wneg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp (posEvalSet_weylPointTrans_eq P b hu ha) α
  have hWneg_xor : ∀ α : ι, (α ∈ Wneg) ↔ (-α ∉ Wneg) := by
    intro α; rw [hWneg_mem α, hWneg_mem (-α)]
    constructor
    · rintro ⟨β, hβ, rfl⟩ ⟨β', hβ', hβ'_eq⟩
      rw [neg_neg] at hβ'_eq
      have hneg_w : P.weylGroupToPerm w (-β') = -(P.weylGroupToPerm w β') :=
        P.weylGroupToPerm_neg w β'
      have hβ_eq : β = -β' := (P.weylGroupToPerm w).injective (by
        rw [hneg_w]; exact hβ'_eq.symm)
      rw [hβ_eq, mem_posRoots, Base.IsPos.neg_iff_not] at hβ
      exact hβ ((mem_posRoots P b β').mp hβ')
    · intro hnot
      set β := -(P.weylGroupToPerm w⁻¹ α)
      have hwβ : -(P.weylGroupToPerm w β) = α := by
        change -(P.weylGroupToPerm w (-(P.weylGroupToPerm w⁻¹ α))) = α
        rw [P.weylGroupToPerm_neg, neg_neg, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel,
          map_one]; rfl
      refine ⟨β, (mem_posRoots P b β).mpr ?_, hwβ⟩
      by_contra hnb; apply hnot
      refine ⟨-β, (mem_posRoots P b (-β)).mpr ((Base.IsPos.neg_iff_not b β).mpr hnb), ?_⟩
      rw [P.weylGroupToPerm_neg, neg_neg, ← neg_inj, hwβ, neg_neg]
  set f_neg : ι → ℤ := fun α ↦
    if P.root' α (P.coweightAct v b_J) < 0 then -⌊P.root' α (P.coweightAct w lam.1 - a)⌋ else 0
  have hlhs_neg :
      (-∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, ⌊-P.root' α a⌋) -
        (∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, intRootEval P w lam α) =
      ∑ α : ι, f_neg α := by
    have hlhs_neg_sum :
        (-∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, ⌊-P.root' α a⌋) -
          (∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, intRootEval P w lam α) =
        ∑ α : ι with P.root' α (P.coweightAct v b_J) < 0,
          (-⌊P.root' α (P.coweightAct w lam.1 - a)⌋) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hfl_add α]; ring
    rw [hlhs_neg_sum, ← Finset.sum_filter]
  have hcomp_eq : Wnegᶜ = Wneg.image (fun α ↦ -α) := by
    ext α; simp only [Finset.mem_compl, Finset.mem_image]
    exact ⟨fun hnot ↦ ⟨-α, (hWneg_xor (-α)).mpr (by simpa using hnot), neg_neg α⟩,
      fun ⟨γ, hγ, hγeq⟩ ↦ hγeq ▸ (hWneg_xor γ).mp hγ⟩
  have hsum_univ : (∑ α : ι, f_neg α) = ∑ α ∈ Wneg, (f_neg α + f_neg (-α)) := by
    rw [← Finset.sum_add_sum_compl Wneg f_neg, hcomp_eq,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h), ← Finset.sum_add_distrib]
  have hlhs_total :
      (∑ α ∈ Wneg, ⌊P.root' α (P.coweightAct w lam.1 - a)⌋) +
        (-∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, ⌊-P.root' α a⌋) -
        (∑ α : ι with P.root' α (P.coweightAct v b_J) < 0, intRootEval P w lam α) =
      ∑ α ∈ Wneg, (⌊P.root' α (P.coweightAct w lam.1 - a)⌋ + f_neg α + f_neg (-α)) := by
    rw [add_sub_assoc, hlhs_neg, hsum_univ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hlhs_total]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hneg_root : ∀ x : N, P.root' (-α) x = -P.root' α x := fun x ↦ by
    change P.root' (P.reflectionPerm α α) x = -P.root' α x; simp
  have hfl_neg_y : ⌊-P.root' α (P.coweightAct w lam.1 - a)⌋ =
      -1 - ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ := by
    obtain ⟨n, hn⟩ := exists_intCast_lt_root'_lt (P := P) (b := b) α
    obtain ⟨hlo, hhi⟩ := hn a ha
    have heq1 : P.root' α (P.coweightAct w lam.1 - a) =
        (intRootEval P w lam α : R) - P.root' α a := by
      rw [intCast_intRootEval, map_sub]
    have hf1 : ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = intRootEval P w lam α - n - 1 := by
      rw [heq1]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hf2 : ⌊-P.root' α (P.coweightAct w lam.1 - a)⌋ = n - intRootEval P w lam α := by
      rw [heq1, neg_sub]
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  have hlhs_f : f_neg α + f_neg (-α) =
      (if P.root' α (P.coweightAct v b_J) < 0 then
        -⌊P.root' α (P.coweightAct w lam.1 - a)⌋ else 0) +
      (if 0 < P.root' α (P.coweightAct v b_J) then
        ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ + 1 else 0) := by
    dsimp only [f_neg]
    rw [hneg_root (P.coweightAct v b_J), hneg_root (P.coweightAct w lam.1 - a), hfl_neg_y]
    by_cases hpos : 0 < P.root' α (P.coweightAct v b_J)
    · have hneg' : -P.root' α (P.coweightAct v b_J) < 0 := neg_lt_zero.mpr hpos
      simp only [hpos, hneg', ite_true]; ring
    · have hneg' : ¬ (-P.root' α (P.coweightAct v b_J) < 0) := fun h ↦ hpos (neg_lt_zero.mp h)
      simp only [hpos, hneg', ite_false]
  rw [add_assoc, hlhs_f, parabolicDegreeDefectSummand_def, Base.parabolicSignA_def,
    Base.parabolicSignB_def]
  rcases lt_trichotomy (P.root' α (P.coweightAct v b_J)) 0 with hlt | heq | hgt
  · have hn1 : ¬ (0 < P.root' α (P.coweightAct v b_J)) := by linarith
    have hn2 : P.root' α (P.coweightAct v b_J) ≠ 0 := hlt.ne
    simp only [hlt, hn1, hn2, ite_true, ite_false]; ring
  · simp only [heq, lt_irrefl, ite_true, ite_false]; ring
  · have hn1 : ¬ (P.root' α (P.coweightAct v b_J) < 0) := by linarith
    simp only [hgt, hn1, ite_true, ite_false]; ring

omit [Fintype ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] in
/-- Every root summand `parabolicDegreeDefectSummand P a b_J w v lam α` on
`0 < α(w(λ) - a)` is a non-negative integer. -/
theorem parabolicDegreeDefect_summand_nonneg {w v : P.weylGroup} {lam : P.corootSpan ℤ}
    {a : N} (b_J : N) {α : ι}
    (hα : 0 < P.root' α (P.coweightAct w lam.1 - a)) :
    0 ≤ parabolicDegreeDefectSummand P a b_J w v lam α := by
  have hfl : 0 ≤ ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ := Int.floor_nonneg.mpr hα.le
  rw [parabolicDegreeDefectSummand_def, Base.parabolicSignA_def, Base.parabolicSignB_def]
  rcases lt_trichotomy (P.root' α (P.coweightAct v b_J)) 0 with hlt | heq | hgt
  · have hn1 : ¬ (0 < P.root' α (P.coweightAct v b_J)) := by linarith
    have hn2 : P.root' α (P.coweightAct v b_J) ≠ 0 := hlt.ne
    simp only [hn1, hn2, ite_false]; omega
  · simp only [heq, lt_irrefl, ite_true, ite_false]; omega
  · simp only [hgt, ite_true]; omega

/-- Non-negativity of the parabolic degree defect: for `w t_λ ∈ W_af⁻`, `v ∈ W / W_J`, and
parabolic coweight `b_J`, `0 ≤ parabolicDegreeDefect P b b_J w v lam`. -/
theorem parabolicDegreeDefect_nonneg {J : Set b.support}
    {w v : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v)
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J) :
    0 ≤ parabolicDegreeDefect P b b_J w v lam := by
  have ha := alcoveBasepoint_mem P b
  rw [parabolicDegreeDefect_eq_sum P b hu hv ha hbJ]
  exact Finset.sum_nonneg fun α hα ↦
    parabolicDegreeDefect_summand_nonneg P b_J (Finset.mem_filter.mp hα).2

omit [Fintype ι] [P.IsIrreducible] in
private lemma mem_parabolic_iff_mapsTo_unipotentRadicalRoots [Finite ι] {J : Set b.support}
    {z : P.weylGroup} :
    z ∈ (weylCoxeterSystem P b).parabolic J ↔
      MapsTo (P.weylGroupToPerm z) (b.unipotentRadicalRoots J) (posRoots P b) := by
  refine ⟨fun hz γ hγ ↦ b.unipotentRadicalRoots_subset_posRoots J
      (b.mapsTo_unipotentRadicalRoots_of_mem_parabolic hz hγ), fun hmaps ↦ ?_⟩
  obtain ⟨p, ⟨hq, hu, rfl⟩, -⟩ :=
    (weylCoxeterSystem P b).existsUnique_isMinimalCosetRep_mul J z
  rcases p with ⟨q, u⟩
  dsimp only at hq hu hmaps ⊢
  suffices hq1 : q = 1 by rw [hq1, one_mul]; exact hu
  have hmaps_q : MapsTo (P.weylGroupToPerm q) (posRoots P b) (posRoots P b) := by
    intro γ hγ
    by_cases hlevi : γ ∈ P.leviSet (Subtype.val '' J)
    · exact b.mapsTo_leviPosRoots_posRoots_of_isMinimalCosetRep hq
        (b.mem_leviPosRoots.mpr ⟨(mem_posRoots P b γ).mp hγ, hlevi⟩)
    · have hγ_u : γ ∈ b.unipotentRadicalRoots J :=
        b.mem_unipotentRadicalRoots.mpr ⟨(mem_posRoots P b γ).mp hγ, hlevi⟩
      have huinv_γ : P.weylGroupToPerm u⁻¹ γ ∈ b.unipotentRadicalRoots J :=
        b.mapsTo_unipotentRadicalRoots_of_mem_parabolic (inv_mem hu) hγ_u
      have himg := hmaps huinv_γ
      have heq_q : P.weylGroupToPerm (q * u) (P.weylGroupToPerm u⁻¹ γ) = P.weylGroupToPerm q γ := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
      rwa [heq_q] at himg
  exact eq_one_of_mapsTo_posRoots (b := b) hmaps_q

omit [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] [P.IsIrreducible] in
private lemma weylGroupToPerm_mem_leviSet_of_inv_mul_mem_parabolic [Finite ι] {J : Set b.support}
    {v w : P.weylGroup} (hcoset : w⁻¹ * v ∈ (weylCoxeterSystem P b).parabolic J) {β : ι}
    (hβ_pos : β ∈ posRoots P b) (hβ_levi : β ∈ P.leviSet (Subtype.val '' J)) :
    P.weylGroupToPerm (v⁻¹ * w) β ∈ P.leviSet (Subtype.val '' J) := by
  let := P.indexNeg
  by_contra hnot
  by_cases hp : b.IsPos (P.weylGroupToPerm (v⁻¹ * w) β)
  · have hback := b.mapsTo_unipotentRadicalRoots_of_mem_parabolic hcoset
      (b.mem_unipotentRadicalRoots.mpr ⟨hp, hnot⟩)
    have hβ_back : P.weylGroupToPerm (w⁻¹ * v) (P.weylGroupToPerm (v⁻¹ * w) β) = β := by
      rw [← Equiv.Perm.mul_apply, ← map_mul]
      have : (w⁻¹ * v) * (v⁻¹ * w) = 1 := by group
      rw [this, map_one]; rfl
    rw [hβ_back] at hback
    exact (b.mem_unipotentRadicalRoots.mp hback).2 hβ_levi
  · have hnp : b.IsPos (-(P.weylGroupToPerm (v⁻¹ * w) β)) := (Base.IsPos.neg_iff_not b _).mpr hp
    have hnot_neg : -(P.weylGroupToPerm (v⁻¹ * w) β) ∉ P.leviSet (Subtype.val '' J) :=
      fun hm ↦ hnot (by simpa using (P.isSymmetricSet_iff.mp (P.isSymmetricSet_leviSet _)) hm)
    have hback := b.mapsTo_unipotentRadicalRoots_of_mem_parabolic hcoset
      (b.mem_unipotentRadicalRoots.mpr ⟨hnp, hnot_neg⟩)
    have hβ_back : P.weylGroupToPerm (w⁻¹ * v) (-(P.weylGroupToPerm (v⁻¹ * w) β)) = -β := by
      rw [P.weylGroupToPerm_neg, ← Equiv.Perm.mul_apply, ← map_mul]
      have : (w⁻¹ * v) * (v⁻¹ * w) = 1 := by group
      rw [this, map_one]; rfl
    rw [hβ_back] at hback
    exact ((Base.IsPos.neg_iff_not b β).mp (b.mem_unipotentRadicalRoots.mp hback).1)
      ((mem_posRoots P b β).mp hβ_pos)

/-- Parabolic dimension-zero combinatorial characterization: for `u = w t_λ ∈ W_af⁻`,
`v ∈ W / W_J` (`IsMinimalCosetRep J v`), and any parabolic coweight `b_J`,
`parabolicDegreeDefect P b b_J w v lam = 0 ↔ w⁻¹ * v ∈ W_J ∧ b.IsParabolicAffine J w lam`. -/
theorem parabolicDegreeDefect_eq_zero_iff {J : Set b.support}
    {w v : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v)
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J) :
    parabolicDegreeDefect P b b_J w v lam = 0 ↔
      w⁻¹ * v ∈ (weylCoxeterSystem P b).parabolic J ∧ b.IsParabolicAffine J w lam := by
  classical
  let := P.indexNeg
  set a := alcoveBasepoint P b
  have ha : a ∈ fundamentalAlcove P b := alcoveBasepoint_mem P b
  rw [parabolicDegreeDefect_eq_sum P b hu hv ha hbJ]
  set Wneg : Finset ι :=
    Finset.univ.filter fun α : ι ↦ 0 < P.root' α (P.coweightAct w lam.1 - a)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun α hα ↦
    parabolicDegreeDefect_summand_nonneg P b_J (Finset.mem_filter.mp hα).2]
  have hWneg_mem : ∀ α : ι, α ∈ Wneg ↔ ∃ β ∈ posRoots P b, -(P.weylGroupToPerm w β) = α := by
    intro α; simp only [Wneg, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp (posEvalSet_weylPointTrans_eq P b hu ha) α
  have hterm_zero : ∀ α ∈ Wneg,
      parabolicDegreeDefectSummand P a b_J w v lam α = 0 ↔
        P.root' α (P.coweightAct v b_J) < 0 ∨
        (P.root' α (P.coweightAct v b_J) = 0 ∧ ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = 0) := by
    intro α hα
    have hfl : 0 ≤ ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ :=
      Int.floor_nonneg.mpr (Finset.mem_filter.mp hα).2.le
    rw [parabolicDegreeDefectSummand_def, Base.parabolicSignA_def, Base.parabolicSignB_def]
    rcases lt_trichotomy (P.root' α (P.coweightAct v b_J)) 0 with hlt | heq | hgt
    · have hn1 : ¬ (0 < P.root' α (P.coweightAct v b_J)) := by linarith
      have hn2 : P.root' α (P.coweightAct v b_J) ≠ 0 := hlt.ne
      simp only [hn1, hn2, ite_false]
      exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by ring⟩
    · simp only [heq, lt_irrefl, ite_true, ite_false, sub_zero, one_mul, add_zero, true_and,
        false_or]
    · have hn1 : ¬ (P.root' α (P.coweightAct v b_J) < 0) := by linarith
      have hn2 : P.root' α (P.coweightAct v b_J) ≠ 0 := hgt.ne'
      simp only [hgt, hn1, hn2, ite_true, false_and, or_false]
      refine ⟨fun h ↦ ?_, False.elim⟩
      have : (1 - (-1 : ℤ)) * ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ + 1 = 0 := h
      omega
  have hfl_zero_iff : ∀ α ∈ Wneg,
      ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = 0 ↔
        (b.IsPos α → P.root' α (P.coweightAct w lam.1) = 1) ∧
        (¬ b.IsPos α → P.root' α (P.coweightAct w lam.1) = 0) := by
    intro α _
    have heq_m : P.root' α (P.coweightAct w lam.1 - a) =
        (intRootEval P w lam α : R) - P.root' α a := by
      rw [intCast_intRootEval, map_sub]
    obtain ⟨ha1, _⟩ := (P.mem_fundamentalAlcove b).mp ha
    by_cases hp : b.IsPos α
    · obtain ⟨hlo, hhi⟩ := (mem_fundamentalAlcove_iff_forall_isPos.mp ha) α hp
      have hfl_eq : ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = intRootEval P w lam α - 1 := by
        rw [heq_m]
        exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl_eq]
      simp only [hp, not_true_eq_false, IsEmpty.forall_iff, and_true, forall_const]
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
      · have hm1 : intRootEval P w lam α = 1 := by omega
        rw [← intCast_intRootEval, hm1, Int.cast_one]
      · have hm1 : (intRootEval P w lam α : R) = (1 : ℤ) := by
          rw [intCast_intRootEval, h1, Int.cast_one]
        have := Int.cast_injective hm1
        omega
    · have hhi : P.root' α a < 0 := root'_neg_of_not_isPos ha1 hp
      have hlo : -1 < P.root' α a := neg_one_lt_root'_of_mem_fundamentalAlcove ha α
      have hfl_eq : ⌊P.root' α (P.coweightAct w lam.1 - a)⌋ = intRootEval P w lam α := by
        rw [heq_m]
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hfl_eq]
      simp only [hp, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · rw [← intCast_intRootEval, h0, Int.cast_zero]
      · have hm0 : (intRootEval P w lam α : R) = (0 : ℤ) := by
          rw [intCast_intRootEval, h0, Int.cast_zero]
        exact Int.cast_injective hm0
  constructor
  · intro hall
    have hcoset : w⁻¹ * v ∈ (weylCoxeterSystem P b).parabolic J := by
      rw [mem_parabolic_iff_mapsTo_unipotentRadicalRoots]
      intro δ hδ; rw [mem_posRoots]; by_contra hnotpos
      set β := -(P.weylGroupToPerm (w⁻¹ * v) δ)
      have hβ_pos : β ∈ posRoots P b :=
        (mem_posRoots P b β).mpr ((Base.IsPos.neg_iff_not b _).mpr hnotpos)
      set α := -(P.weylGroupToPerm w β)
      have hα_mem : α ∈ Wneg := (hWneg_mem α).mpr ⟨β, hβ_pos, rfl⟩
      have hα_eq : α = P.weylGroupToPerm v δ := by
        change -(P.weylGroupToPerm w (-(P.weylGroupToPerm (w⁻¹ * v) δ))) = P.weylGroupToPerm v δ
        rw [P.weylGroupToPerm_neg, neg_neg, ← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc,
          mul_inv_cancel, one_mul]
      have hα_eval : 0 < P.root' α (P.coweightAct v b_J) := by
        rw [hα_eq, P.root'_weylGroupToPerm_coweightAct]
        exact b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ hδ
      rcases (hterm_zero α hα_mem).mp (hall α hα_mem) with hlt | ⟨heq, _⟩ <;> linarith
    refine ⟨hcoset, (b.isParabolicRootCondition_iff_isParabolicAffine J w lam).mp ?_⟩
    rw [b.isParabolicRootCondition_def]
    rintro α ⟨β, hβ, rfl⟩
    have hβ_pos : β ∈ posRoots P b := b.leviPosRoots_subset_posRoots J hβ
    have hα_mem : P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β) ∈ Wneg :=
      (hWneg_mem _).mpr ⟨β, hβ_pos, rfl⟩
    have hα_zero : P.root' (P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β))
        (P.coweightAct v b_J) = 0 := by
      rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, P.root'_coweightAct]
      have hv_inv_w : P.weylGroupToPerm v⁻¹ (P.weylGroupToPerm w β) =
          P.weylGroupToPerm (v⁻¹ * w) β := by rw [map_mul]; rfl
      rw [hv_inv_w]
      have hlevi_z := weylGroupToPerm_mem_leviSet_of_inv_mul_mem_parabolic P b hcoset hβ_pos
        (b.leviPosRoots_subset_leviSet J hβ)
      rw [b.root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight hbJ hlevi_z, neg_zero]
    rcases (hterm_zero _ hα_mem).mp (hall _ hα_mem) with hlt | ⟨_, hfl0⟩
    · linarith
    · exact (hfl_zero_iff _ hα_mem).mp hfl0
  · rintro ⟨hcoset, hLS⟩ α hα_mem
    have hC := (b.isParabolicRootCondition_def J w lam).mp
      ((b.isParabolicRootCondition_iff_isParabolicAffine J w lam).mpr hLS)
    obtain ⟨β, hβ_pos, rfl⟩ := (hWneg_mem α).mp hα_mem
    rw [hterm_zero _ hα_mem]
    by_cases hβ_levi : β ∈ P.leviSet (Subtype.val '' J)
    · right
      have hβJ : β ∈ b.leviPosRoots J :=
        b.mem_leviPosRoots.mpr ⟨(mem_posRoots P b β).mp hβ_pos, hβ_levi⟩
      have hα_zero : P.root' (-(P.weylGroupToPerm w β)) (P.coweightAct v b_J) = 0 := by
        change P.root' (P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β))
          (P.coweightAct v b_J) = 0
        rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, P.root'_coweightAct]
        have hv_inv_w : P.weylGroupToPerm v⁻¹ (P.weylGroupToPerm w β) =
            P.weylGroupToPerm (v⁻¹ * w) β := by rw [map_mul]; rfl
        rw [hv_inv_w]
        have hlevi_z := weylGroupToPerm_mem_leviSet_of_inv_mul_mem_parabolic P b hcoset hβ_pos
          hβ_levi
        rw [b.root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight hbJ hlevi_z, neg_zero]
      exact ⟨hα_zero, (hfl_zero_iff _ hα_mem).mpr (hC _ ⟨β, hβJ, rfl⟩)⟩
    · left
      have hβ_unip : β ∈ b.unipotentRadicalRoots J :=
        b.mem_unipotentRadicalRoots.mpr ⟨(mem_posRoots P b β).mp hβ_pos, hβ_levi⟩
      have hz : v⁻¹ * w ∈ (weylCoxeterSystem P b).parabolic J := by
        simpa [mul_inv_rev] using inv_mem hcoset
      have hγ_unip : P.weylGroupToPerm (v⁻¹ * w) β ∈ b.unipotentRadicalRoots J :=
        b.mapsTo_unipotentRadicalRoots_of_mem_parabolic hz hβ_unip
      change P.root' (P.reflectionPerm (P.weylGroupToPerm w β) (P.weylGroupToPerm w β))
        (P.coweightAct v b_J) < 0
      rw [P.root'_reflectionPerm_self, LinearMap.neg_apply, P.root'_coweightAct]
      have hv_inv_w : P.weylGroupToPerm v⁻¹ (P.weylGroupToPerm w β) =
          P.weylGroupToPerm (v⁻¹ * w) β := by rw [map_mul]; rfl
      rw [hv_inv_w]
      linarith [b.root'_pos_of_mem_unipotentRadicalRoots_of_isParabolicCoweight hbJ hγ_unip]

/-- Coset uniqueness and quotient-lattice congruence when `parabolicDegreeDefect = 0`:
if `u = w t_λ ∈ W_af⁻` and `v ∈ W / W_J` satisfy `parabolicDegreeDefect P b b_J w v lam = 0`,
then `v` is the unique minimal coset representative in `w W_J` and
`v⁻¹(w(λ)) - λ ∈ b.leviCorootSpan J`. -/
theorem eq_and_sub_mem_leviCorootSpan_of_parabolicDegreeDefect_eq_zero {J : Set b.support}
    {w v v' : P.weylGroup} {lam : P.corootSpan ℤ}
    (hu : IsGrassmannianCosetRep P b (P.weylPointTrans w lam))
    (hv : (weylCoxeterSystem P b).IsMinimalCosetRep J v)
    (hv' : (weylCoxeterSystem P b).IsMinimalCosetRep J v')
    (hcoset' : w⁻¹ * v' ∈ (weylCoxeterSystem P b).parabolic J)
    {b_J : N} (hbJ : b.IsParabolicCoweight J b_J)
    (hzero : parabolicDegreeDefect P b b_J w v lam = 0) :
    v = v' ∧ P.coweightAct v⁻¹ (P.coweightAct w lam.1) - lam.1 ∈ b.leviCorootSpan J := by
  obtain ⟨hcoset, -⟩ := (parabolicDegreeDefect_eq_zero_iff P b hu hv hbJ).mp hzero
  have hv_inv_v' : v⁻¹ * v' ∈ (weylCoxeterSystem P b).parabolic J := by
    have : v⁻¹ * v' = (w⁻¹ * v)⁻¹ * (w⁻¹ * v') := by group
    rw [this]; exact mul_mem (inv_mem hcoset) hcoset'
  exact ⟨hv.eq_of_inv_mul_mem (weylCoxeterSystem P b) hv' hv_inv_v',
    b.coweightAct_inv_coweightAct_sub_mem_leviCorootSpan hcoset lam⟩

end AlcoveFloorSumAndDimZero

/-! ### 3. Concrete `A₂` floor-sum and dimension-zero sharpness witnesses -/

section Witnesses

private lemma a2_theta_posRoots_ge_one (ht : (DynkinType.A 2).Valid) :
    let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let P := (DynkinType.A 2).rationalRootSystem ht
    let b := (DynkinType.A 2).rationalBase ht
    let α₀ : b.support := (DynkinType.A 2).simpleSupportEquiv ht ⟨0, by decide⟩
    let α₁ : b.support := (DynkinType.A 2).simpleSupportEquiv ht ⟨1, by decide⟩
    (∀ s ∈ b.support, P.root' s (P.coroot α₀.1 + P.coroot α₁.1) = 1) ∧
      (∀ β ∈ posRoots P b, 1 ≤ P.root' β (P.coroot α₀.1 + P.coroot α₁.1)) ∧
      P.pairing α₀.1 α₁.1 = -1 := by
  intro _ P b α₀ α₁
  let e := (DynkinType.A 2).simpleSupportEquiv ht
  have hpair : ∀ i j : Fin (DynkinType.A 2).rank, i ≠ j →
      P.pairing (e i).1 (e j).1 = -1 := fun i j hij ↦ by
    have hA : (DynkinType.A 2).cartanMatrix i j = -1 := by
      rw [DynkinType.cartanMatrix_A 2]
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
    have hp : P.pairingIn ℤ (e i).1 (e j).1 = -1 :=
      (DynkinType.cartanMatrix_rationalBase (DynkinType.A 2) ht i j).trans hA
    rw [← P.algebraMap_pairingIn ℤ (e i).1 (e j).1, hp]; norm_num
  have hpair01 : P.pairing α₀.1 α₁.1 = -1 := hpair ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hpair10 : P.pairing α₁.1 α₀.1 = -1 := hpair ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
  have hsupp_or : ∀ s : Fin (DynkinType.A 2).numRoots, s ∈ b.support → s = α₀.1 ∨ s = α₁.1 := by
    intro s hs; obtain ⟨k, hk⟩ := e.surjective ⟨s, hs⟩
    fin_cases k
    · exact Or.inl (congrArg Subtype.val hk).symm
    · exact Or.inr (congrArg Subtype.val hk).symm
  have heval_θ : ∀ s ∈ b.support, P.root' s (P.coroot α₀.1 + P.coroot α₁.1) = 1 := by
    intro s hs; rcases hsupp_or s hs with rfl | rfl
    · rw [map_add, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing, P.pairing_same, hpair01]
      norm_num
    · rw [map_add, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing, hpair10, P.pairing_same]
      norm_num
  have hpos_ge_one : ∀ β ∈ posRoots P b, 1 ≤ P.root' β (P.coroot α₀.1 + P.coroot α₁.1) := by
    intro β hβ
    obtain ⟨f, -, hf⟩ := exists_root_eq_sum_nat_of_mem_posRoots P b hβ
    have hex : ∃ s ∈ b.support, f s ≠ 0 := by
      by_contra! hall
      have h0 : P.root β = 0 := by
        rw [hf]; exact Finset.sum_eq_zero fun t ht ↦ by rw [hall t ht, zero_smul]
      exact P.ne_zero β h0
    rcases hex with ⟨s₀, hs₀, hfs₀⟩
    have heval : P.root' β (P.coroot α₀.1 + P.coroot α₁.1) = ∑ s ∈ b.support, (f s : ℚ) := by
      change P.toPerfPair (P.root β) (P.coroot α₀.1 + P.coroot α₁.1) = _
      rw [hf, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [map_nsmul, LinearMap.smul_apply]
      change f s • P.root' s (P.coroot α₀.1 + P.coroot α₁.1) = (f s : ℚ)
      rw [heval_θ s hs, nsmul_one]
    rw [heval]
    have hs₀_le : (f s₀ : ℚ) ≤ ∑ s ∈ b.support, (f s : ℚ) :=
      Finset.single_le_sum (fun s _ ↦ Nat.cast_nonneg _) hs₀
    have hf1 : (1 : ℚ) ≤ (f s₀ : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hfs₀
    linarith
  exact ⟨heval_θ, hpos_ge_one, hpair01⟩

private lemma a2_simple_isMinimalCosetRep (ht : (DynkinType.A 2).Valid) :
    let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let P := (DynkinType.A 2).rationalRootSystem ht
    let b := (DynkinType.A 2).rationalBase ht
    let e := (DynkinType.A 2).simpleSupportEquiv ht
    let α₀ : b.support := e ⟨0, by decide⟩
    let α₁ : b.support := e ⟨1, by decide⟩
    (weylCoxeterSystem P b).IsMinimalCosetRep ({α₀} : Set b.support) (weylGroup.ofIdx P α₁.1) ∧
      (1 : P.weylGroup)⁻¹ * weylGroup.ofIdx P α₁.1 ∉
        (weylCoxeterSystem P b).parabolic ({α₀} : Set b.support) := by
  intro _ P b e α₀ α₁
  let J₀ : Set b.support := {α₀}
  let v₁ := weylGroup.ofIdx P α₁.1
  let b_J := P.coroot α₀.1 + 2 • P.coroot α₁.1
  have hbJ : b.IsParabolicCoweight J₀ b_J :=
    (a2_parabolicAffine_grassmannian_witness).2.2.2.2.2.1
  have hpair01 := (a2_theta_posRoots_ge_one ht).2.2
  have hv₁_min : (weylCoxeterSystem P b).IsMinimalCosetRep J₀ v₁ := by
    have hright : b.IsMinimalRightCosetRep J₀ v₁⁻¹ := by
      rw [b.isMinimalRightCosetRep_iff_pos]
      intro j hj; rw [mem_singleton_iff] at hj; subst hj
      have hv_eq : P.weylGroupToPerm v₁⁻¹⁻¹ α₀.1 = P.reflectionPerm α₁.1 α₀.1 := by
        rw [inv_inv]; exact weylGroupToPerm_ofIdx_apply P α₁.1 α₀.1
      rw [hv_eq, mem_posRoots]
      have hroot : P.root (P.reflectionPerm α₁.1 α₀.1) = P.root α₀.1 + P.root α₁.1 := by
        rw [P.root_reflectionPerm, P.reflection_apply_root, hpair01]; module
      obtain ⟨ha1, _⟩ := (P.mem_fundamentalAlcove b).mp (alcoveBasepoint_mem P b)
      by_contra hnp
      have hneg := root'_neg_of_not_isPos ha1 hnp
      have hp0 := root'_pos_of_isPos ha1 (b.isPos_of_mem_support α₀.2)
      have hp1 := root'_pos_of_isPos ha1 (b.isPos_of_mem_support α₁.2)
      have hsum_pos : P.root' (P.reflectionPerm α₁.1 α₀.1) (alcoveBasepoint P b) =
          P.root' α₀.1 (alcoveBasepoint P b) + P.root' α₁.1 (alcoveBasepoint P b) := by
        change P.toPerfPair (P.root (P.reflectionPerm α₁.1 α₀.1)) _ = _
        rw [hroot, map_add, LinearMap.add_apply]; rfl
      linarith
    have hmin_inv := b.isMinimalRightCosetRep_iff_isMinimalCosetRep_inv.mp hright
    rwa [inv_inv] at hmin_inv
  have hv₁_not_par : (1 : P.weylGroup)⁻¹ * v₁ ∉ (weylCoxeterSystem P b).parabolic J₀ := by
    obtain ⟨_, hbJ2⟩ := b.isParabolicCoweight_iff J₀ b_J |>.mp hbJ
    rw [inv_one, one_mul]; intro hmem
    have hmaps := b.mapsTo_unipotentRadicalRoots_of_mem_parabolic hmem
    have hα1_unip : α₁.1 ∈ b.unipotentRadicalRoots J₀ := by
      refine b.mem_unipotentRadicalRoots.mpr ⟨b.isPos_of_mem_support α₁.2, fun hlevi ↦ ?_⟩
      have h0 := b.root'_eq_zero_of_mem_leviSet_of_isParabolicCoweight hbJ hlevi
      have hnotmem : α₁ ∉ J₀ := by
        rw [mem_singleton_iff]; intro heq; have := e.injective heq; simp at this
      exact (hbJ2 α₁ hnotmem).ne' h0
    have himg := hmaps hα1_unip
    have hv_self : P.weylGroupToPerm v₁ α₁.1 = P.reflectionPerm α₁.1 α₁.1 :=
      weylGroupToPerm_ofIdx_apply P α₁.1 α₁.1
    rw [hv_self] at himg
    have h1 : 0 < b.height (P.reflectionPerm α₁.1 α₁.1) :=
      b.isPos_iff.mp (b.mem_unipotentRadicalRoots.mp himg).1
    have h2 : 0 < b.height α₁.1 := b.isPos_iff.mp (b.isPos_of_mem_support α₁.2)
    have hn : b.height (P.reflectionPerm α₁.1 α₁.1) = -b.height α₁.1 :=
      b.height_reflectionPerm_self α₁.1
    rw [hn] at h1; omega
  exact ⟨hv₁_min, hv₁_not_par⟩

/-- Concrete `A₂` witness for `parabolicDegreeDefect` and its hypothesis sharpness:
for `J = {α₀}`, parabolic coweight `b_J = α₀^∨ + 2 α₁^∨`, `w = s_{α₀}`, and
`μ = -(α₀^∨ + α₁^∨)`:
1. `w t_μ ∈ W_af⁻`, `(w, μ) ∈ (W^J)_af`, and `1 ∈ W / W_J` lies in `w W_J`, so
   `parabolicDegreeDefect P b b_J w 1 μ = 0`;
2. dropping `(w, μ) ∈ (W^J)_af` by taking `μ' = -2 • (α₀^∨ + α₁^∨)` yields `w t_{μ'} ∈ W_af⁻`
   with `0 < parabolicDegreeDefect P b b_J w 1 μ'`;
3. dropping `v ∈ w W_J` by taking `v = s_{α₁} ∈ W / W_J` yields
   `0 < parabolicDegreeDefect P b b_J 1 v 0`. -/
theorem a2_alcoveFloorSum_dimensionZero_witness :
    let ht : (DynkinType.A 2).Valid := by decide
    let _ : Nonempty (Fin (DynkinType.A 2).numRoots) := ⟨⟨0, by decide⟩⟩
    let P := (DynkinType.A 2).rationalRootSystem ht
    let b := (DynkinType.A 2).rationalBase ht
    let e := (DynkinType.A 2).simpleSupportEquiv ht
    let α₀ : b.support := e ⟨0, by decide⟩
    let α₁ : b.support := e ⟨1, by decide⟩
    let J₀ : Set b.support := {α₀}
    let b_J := P.coroot α₀.1 + 2 • P.coroot α₁.1
    let w := weylGroup.ofIdx P α₀.1
    let v₁ := weylGroup.ofIdx P α₁.1
    let hθ_mem : P.coroot α₀.1 + P.coroot α₁.1 ∈ P.corootSpan ℤ :=
      add_mem (subset_span (mem_range_self α₀.1)) (subset_span (mem_range_self α₁.1))
    let μ : P.corootSpan ℤ := ⟨-(P.coroot α₀.1 + P.coroot α₁.1), neg_mem hθ_mem⟩
    let μ2 : P.corootSpan ℤ := ⟨-(2 : ℤ) • (P.coroot α₀.1 + P.coroot α₁.1), zsmul_mem hθ_mem (-2)⟩
    IsGrassmannianCosetRep P b (P.weylPointTrans w μ) ∧
      parabolicDegreeDefect P b b_J w 1 μ = 0 ∧
      IsGrassmannianCosetRep P b (P.weylPointTrans w μ2) ∧
      0 < parabolicDegreeDefect P b b_J w 1 μ2 ∧
      (weylCoxeterSystem P b).IsMinimalCosetRep J₀ v₁ ∧
      0 < parabolicDegreeDefect P b b_J 1 v₁ 0 := by
  intro ht _ P b e α₀ α₁ J₀ b_J w v₁ hθ_mem μ μ2
  have hbJ : b.IsParabolicCoweight J₀ b_J :=
    (a2_parabolicAffine_grassmannian_witness).2.2.2.2.2.1
  obtain ⟨heval_θ, hpos_ge_one, -⟩ := a2_theta_posRoots_ge_one ht
  obtain ⟨hv₁_min, hv₁_not_par⟩ := a2_simple_isMinimalCosetRep ht
  have hu_μ : IsGrassmannianCosetRep P b (P.weylPointTrans w μ) := by
    rw [isGrassmannianCosetRep_weylPointTrans_iff_intPair]
    intro β hβ
    have hle : P.root' β μ.1 ≤ -1 := by
      change P.root' β (-(P.coroot α₀.1 + P.coroot α₁.1)) ≤ -1
      rw [map_neg]; linarith [hpos_ge_one β hβ]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ hle⟩
  have hu_μ2 : IsGrassmannianCosetRep P b (P.weylPointTrans w μ2) := by
    rw [isGrassmannianCosetRep_weylPointTrans_iff_intPair]
    intro β hβ
    have hle : P.root' β μ2.1 ≤ -1 := by
      change P.root' β (-(2 : ℤ) • (P.coroot α₀.1 + P.coroot α₁.1)) ≤ -1
      rw [map_zsmul, zsmul_eq_mul]; push_cast; linarith [hpos_ge_one β hβ]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ hle⟩
  have hw_in_J0 : w⁻¹ * 1 ∈ (weylCoxeterSystem P b).parabolic J₀ := by
    rw [mul_one, weylGroup.ofIdx_inv_eq, ← weylCoxeterSystem_simple P b α₀]
    exact (weylCoxeterSystem P b).simple_mem_parabolic (mem_singleton α₀)
  have hw_α0_not : ¬ b.IsPos (P.weylGroupToPerm w α₀.1) := fun hp ↦ by
    rw [weylGroupToPerm_ofIdx_apply P α₀.1 α₀.1] at hp
    have h1 : 0 < b.height (P.reflectionPerm α₀.1 α₀.1) := b.isPos_iff.mp hp
    have h2 : 0 < b.height α₀.1 := b.isPos_iff.mp (b.isPos_of_mem_support α₀.2)
    have hn : b.height (P.reflectionPerm α₀.1 α₀.1) = -b.height α₀.1 :=
      b.height_reflectionPerm_self α₀.1
    rw [hn] at h1; omega
  have hLS_μ : b.IsParabolicAffine J₀ w μ := by
    rw [b.isParabolicAffine_iff, b.leviPosRoots_singleton α₀]
    intro β hβ; rw [mem_singleton_iff] at hβ; subst hβ
    refine ⟨fun _ ↦ ?_, fun hp ↦ (hw_α0_not hp).elim⟩
    change P.root' α₀.1 (-(P.coroot α₀.1 + P.coroot α₁.1)) = -1
    rw [map_neg, heval_θ α₀.1 α₀.2]
  have hdef0 : parabolicDegreeDefect P b b_J w 1 μ = 0 :=
    (parabolicDegreeDefect_eq_zero_iff P b hu_μ
      ((weylCoxeterSystem P b).isMinimalCosetRep_one J₀) hbJ).mpr ⟨hw_in_J0, hLS_μ⟩
  have hnot_LS_μ2 : ¬ b.IsParabolicAffine J₀ w μ2 := by
    rw [b.isParabolicAffine_iff, b.leviPosRoots_singleton α₀]
    intro h
    have hm1 := (h α₀.1 (mem_singleton _)).1 hw_α0_not
    have hev : P.root' α₀.1 μ2.1 = -2 := by
      change P.root' α₀.1 (-(2 : ℤ) • (P.coroot α₀.1 + P.coroot α₁.1)) = -2
      rw [map_zsmul, heval_θ α₀.1 α₀.2, zsmul_eq_mul]; norm_num
    rw [hev] at hm1; norm_num at hm1
  have hdef_μ2_pos : 0 < parabolicDegreeDefect P b b_J w 1 μ2 := by
    have hnn := parabolicDegreeDefect_nonneg P b hu_μ2
      ((weylCoxeterSystem P b).isMinimalCosetRep_one J₀) hbJ
    have hne : parabolicDegreeDefect P b b_J w 1 μ2 ≠ 0 := fun h0 ↦ hnot_LS_μ2
      ((parabolicDegreeDefect_eq_zero_iff P b hu_μ2
        ((weylCoxeterSystem P b).isMinimalCosetRep_one J₀) hbJ).mp h0).2
    omega
  have hu_10 : IsGrassmannianCosetRep P b (P.weylPointTrans 1 0) := by
    rw [P.weylPointTrans_one_zero]; exact isGrassmannianCosetRep_one P b
  have hdef_v1_pos : 0 < parabolicDegreeDefect P b b_J 1 v₁ 0 := by
    have hnn := parabolicDegreeDefect_nonneg P b hu_10 hv₁_min hbJ
    have hne : parabolicDegreeDefect P b b_J 1 v₁ 0 ≠ 0 := fun h0 ↦ hv₁_not_par
      ((parabolicDegreeDefect_eq_zero_iff P b hu_10 hv₁_min hbJ).mp h0).1
    exact lt_of_le_of_ne hnn hne.symm
  exact ⟨hu_μ, hdef0, hu_μ2, hdef_μ2_pos, hv₁_min, hdef_v1_pos⟩

end Witnesses

end AffineCoxeter

end RootPairing
