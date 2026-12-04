module

public import PaperLib.Computability.ComputableAnalysis.BanachSpace.Defs

import Mathlib.Data.List.GetD

/-!
# Computable Banach Vector Operations, Operator Combinations, and Witnesses

This module establishes computability of Banach-space linear operations and formal rational
combinations of computable sequences under `banachCauchyRep`, together with computable equivalence
with `cauchyRepReal` on $\mathbb{R}$ and nontrivial positive and negative separation witnesses:

- Computability of `ratCombSeq`, generating basis sequences, and rational-span vectors under
  `banachCauchyRep`.
- Computability of vector negation, addition, subtraction, the norm map, and real scalar
  multiplication on computable Banach spaces.
- Computability of formal rational combinations `ratCombSeq z` and their norms for arbitrary
  computable sequences `z : ℕ → Y` in a computable Banach space.
- Positive and negative witnesses on $\mathbb{R}$ for `IsEffectiveGeneratingSeq` and
  `IsRapidCauchyBanach`, together with computable equivalence between `banachCauchyRep` for
  `fun _ ↦ (1 : ℝ)` and `cauchyRepReal`.

## Main declarations

- `Computability.isComputableMap_ratCombSeq`, `Computability.isComputableMap_generatingSeq`,
  `Computability.isComputablePoint_of_mem_ratLinearSpan`, `Computability.isComputableMap_banachNeg`,
  `Computability.isComputableMap_banachAdd`, `Computability.isComputableMap_banachSub`,
  `Computability.isComputableMap_banachNorm`, `Computability.isComputableMap_banachSMul`,
  `Computability.isComputableMap_ratCombSeq_of_seq`,
  `Computability.isComputableMap_norm_ratCombSeq_of_seq`: computable Banach vector operations and
  operator combinations.
- `Computability.isEffectiveGeneratingSeq_const_one`,
  `Computability.computablyEquiv_banachCauchyRep_const_one`,
  `Computability.not_isEffectiveGeneratingSeq_const_zero`,
  `Computability.exists_dense_not_isEffectiveGeneratingSeq_real`,
  `Computability.exists_isRapidCauchyBanach_real`,
  `Computability.exists_not_isRapidCauchyBanach_real`: positive and negative witnesses on
  $\mathbb{R}$ and computable equivalence with `cauchyRepReal`.
-/

public section

namespace Computability

open Weihrauch

/-! ### Computable Banach vector operations and linear combinations -/

section ComputableOperations

private lemma ofNat_encode_ratList (c : List ℚ) :
    Denumerable.ofNat (List ℚ) (@Encodable.encode (List ℚ) Primcodable.toEncodable c) = c :=
  Denumerable.ofNat_encode c

private abbrev encodeRatCode (q : ℚ) : ℕ :=
  @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRatCode (q : ℚ) :
    Denumerable.ofNat ℚ (encodeRatCode q) = q :=
  Denumerable.ofNat_encode q

private lemma isComputableMap_banach_of_req_code {Z X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {δZ : Representation Z} {e : ℕ → X} {hdense : Dense (ratLinearSpan e)}
    {f : Z → X} {req code : List ℕ → ℕ → ℕ} {C : (ℕ → ℕ) → ℕ → ℕ}
    (hreq_comp : Computable₂ req) (hcode_comp : Computable₂ code)
    (hreq_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → req u m ≤ u.length → req v m = req u m)
    (hcode_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → req u m ≤ u.length → code v m = code u m)
    (heval : ∀ (p : ℕ → ℕ) (m : ℕ), ∃ n : ℕ, req (prefixWord p n) m ≤ n ∧
      code (prefixWord p n) m = C p m)
    (herr : ∀ ⦃p : ℕ → ℕ⦄ ⦃z : Z⦄, z ∈ δZ p → ∀ m : ℕ,
      ‖f z - ratCombSeq e (C p m)‖ ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap δZ (banachCauchyRep hdense) (f : Z →. X) := by
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (C p),
    IsType2Computable.of_req_out hreq_comp hcode_comp hreq_pref hcode_pref heval,
    isRealizer_lift_iff.mpr fun p z hzp ↦ ⟨C p, Part.mem_some _, ?_⟩⟩
  exact mem_banachCauchyRep_of_norm_sub_le (herr hzp)

private lemma isComputableMap_real_of_req_val {Z : Type*} {δZ : Representation Z}
    {f : Z → ℝ} {req : List ℕ → ℕ → ℕ} {val : List ℕ → ℕ → ℚ}
    {R : (ℕ → ℕ) → ℕ → ℚ}
    (hreq_comp : Computable₂ req) (hval_comp : Computable₂ val)
    (hreq_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → req u m ≤ u.length → req v m = req u m)
    (hval_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → req u m ≤ u.length → val v m = val u m)
    (heval : ∀ (p : ℕ → ℕ) (m : ℕ), ∃ n : ℕ, req (prefixWord p n) m ≤ n ∧
      val (prefixWord p n) m = R p m)
    (herr : ∀ ⦃p : ℕ → ℕ⦄ ⦃z : Z⦄, z ∈ δZ p → ∀ m : ℕ,
      |f z - (R p m : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap δZ cauchyRepReal (f : Z →. ℝ) := by
  let Φ : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦ encodeRatCode (R p m)
  have hout : Computable₂ fun w m ↦ encodeRatCode (val w m) :=
    Computable₂.mk (Computable.encode.comp hval_comp)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Φ p),
    IsType2Computable.of_req_out hreq_comp hout hreq_pref
      (fun u v m huv hle ↦ congrArg encodeRatCode (hval_pref huv hle))
      (fun p m ↦ let ⟨n, hle, hv⟩ := heval p m; ⟨n, hle, congrArg encodeRatCode hv⟩),
    isRealizer_lift_iff.mpr fun p z hzp ↦ ⟨Φ p, Part.mem_some _, ?_⟩⟩
  refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
  rw [show Denumerable.ofNat ℚ (Φ p m) = R p m from ofNat_encodeRatCode (R p m)]
  exact herr hzp m

/-- The canonical numbering `ratCombSeq e : ℕ → X` is
`(Representation.natRep, banachCauchyRep hdense)`-computable. -/
theorem isComputableMap_ratCombSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) :
    IsComputableMap Representation.natRep (banachCauchyRep hdense)
      ((ratCombSeq e : ℕ → X) : ℕ →. X) := by
  refine isComputableMap_natRep_iff.mpr ⟨fun m _ ↦ m, Computable.fst.to₂, fun m ↦ ?_⟩
  refine mem_banachCauchyRep_of_norm_sub_le fun _ ↦ ?_
  rw [sub_self, norm_zero]; exact (zpow_pos (by positivity) _).le

/-- The generating sequence `e : ℕ → X` is a computable sequence in `banachCauchyRep hdense`. -/
theorem isComputableMap_generatingSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) :
    IsComputableMap Representation.natRep (banachCauchyRep hdense) (e : ℕ →. X) := by
  have hbasis : IsComputableMap Representation.natRep Representation.natRep
      ((codeBasis : ℕ → ℕ) : ℕ →. ℕ) :=
    isComputableMap_natRep_iff.mpr ⟨fun k _ ↦ codeBasis k,
      (computable_codeBasis.comp Computable.fst).to₂,
      fun k ↦ Representation.mem_natRep_iff.mpr rfl⟩
  have hcomp := (isComputableMap_ratCombSeq hdense).comp_total hbasis
  have heq : (ratCombSeq e ∘ codeBasis) = e := funext (ratCombSeq_codeBasis e)
  rwa [heq] at hcomp

/-- Every vector in `ratLinearSpan e` is a computable point under `banachCauchyRep hdense`. -/
theorem isComputablePoint_of_mem_ratLinearSpan {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e))
    {u : X} (hu : u ∈ ratLinearSpan e) :
    (banachCauchyRep hdense).IsComputablePoint u := by
  rw [← range_ratCombSeq] at hu
  obtain ⟨m, rfl⟩ := hu
  exact (isComputableMap_ratCombSeq hdense).isComputablePoint_apply
    (Representation.isComputablePoint_natRep m)

/-- Vector negation $x \mapsto -x$ is computable on `banachCauchyRep hdense`. -/
theorem isComputableMap_banachNeg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) :
    IsComputableMap (banachCauchyRep hdense) (banachCauchyRep hdense)
      (((- ·) : X → X) : X →. X) := by
  refine isComputableMap_banach_of_req_code
    (req := fun _ m ↦ m + 2)
    (code := fun w m ↦ codeNeg (w.getD (m + 1) 0))
    (C := fun p m ↦ codeNeg (p (m + 1)))
    (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂
    (computable_codeNeg.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (Computable.succ.comp Computable.snd))).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv _ ↦ by rcases huv with ⟨_, rfl⟩; rw [List.getD_append _ _ _ _ (by omega)])
    (fun p m ↦ ⟨m + 2, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)
    fun p x hxp m ↦ ?_
  have hb := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hxp (m + 1)
  have heq : ‖-x - ratCombSeq e (codeNeg (p (m + 1)))‖ =
      ‖x - ratCombSeq e (p (m + 1))‖ := by
    rw [ratCombSeq_codeNeg, ← norm_neg]; congr 1; abel
  rw [heq]; simpa [Nat.cast_add, Nat.cast_one] using hb

/-- Vector addition $(x, x') \mapsto x + x'$ is computable on `banachCauchyRep hdense`. -/
theorem isComputableMap_banachAdd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) :
    IsComputableMap ((banachCauchyRep hdense).prod (banachCauchyRep hdense))
      (banachCauchyRep hdense)
      (((fun xy : X × X ↦ xy.1 + xy.2) : X × X → X) : X × X →. X) := by
  have hidx1 : Computable fun p : List ℕ × ℕ ↦ 2 * (p.2 + 2) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Computable.succ.comp (Computable.succ.comp Computable.snd))
  have hidx2 : Computable fun p : List ℕ × ℕ ↦ 2 * (p.2 + 2) + 1 :=
    Computable.succ.comp hidx1
  refine isComputableMap_banach_of_req_code
    (req := fun _ m ↦ 2 * (m + 2) + 2)
    (code := fun w m ↦ codeAdd (w.getD (2 * (m + 2)) 0) (w.getD (2 * (m + 2) + 1) 0))
    (C := fun p m ↦ codeAdd (fstStream p (m + 2)) (sndStream p (m + 2)))
    (Computable.succ.comp hidx2).to₂
    (computable_codeAdd.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hidx1)
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hidx2)).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv _ ↦ by
      rcases huv with ⟨_, rfl⟩
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)])
    (fun p m ↦ ⟨2 * (m + 2) + 2, le_rfl, by
      rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0,
        fstStream_apply, sndStream_apply]⟩)
    fun p xy hxy m ↦ ?_
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq] at hx; rw [← sndStream_eq_oddSubseq] at hy
  have hbx := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hx (m + 2)
  have hby := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hy (m + 2)
  have htri :
      ‖xy.1 + xy.2 - ratCombSeq e (codeAdd (fstStream p (m + 2)) (sndStream p (m + 2)))‖ ≤
        ‖xy.1 - ratCombSeq e (fstStream p (m + 2))‖ +
          ‖xy.2 - ratCombSeq e (sndStream p (m + 2))‖ := by
    rw [ratCombSeq_codeAdd]
    have heq : xy.1 + xy.2 -
        (ratCombSeq e (fstStream p (m + 2)) + ratCombSeq e (sndStream p (m + 2))) =
        (xy.1 - ratCombSeq e (fstStream p (m + 2))) +
          (xy.2 - ratCombSeq e (sndStream p (m + 2))) := by abel
    rw [heq]; exact norm_add_le _ _
  refine htri.trans ((add_le_add hbx hby).trans_eq ?_)
  rw [show -(((m + 2 : ℕ) : ℤ)) = -((m : ℤ) + 1) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring

/-- Vector subtraction $(x, x') \mapsto x - x'$ is computable on `banachCauchyRep hdense`. -/
theorem isComputableMap_banachSub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (hdense : Dense (ratLinearSpan e)) :
    IsComputableMap ((banachCauchyRep hdense).prod (banachCauchyRep hdense))
      (banachCauchyRep hdense)
      (((fun xy : X × X ↦ xy.1 - xy.2) : X × X → X) : X × X →. X) := by
  have hpair := (isComputableMap_fst (banachCauchyRep hdense) (banachCauchyRep hdense)).prodMk_total
    ((isComputableMap_banachNeg hdense).comp_total
      (isComputableMap_snd (banachCauchyRep hdense) (banachCauchyRep hdense)))
  have hcomp := (isComputableMap_banachAdd hdense).comp_total hpair
  have heq : ((fun xy : X × X ↦ xy.1 + xy.2) ∘
        fun z : X × X ↦ (z.1, ((- ·) ∘ Prod.snd) z)) =
      fun xy : X × X ↦ xy.1 - xy.2 := by funext xy; exact (sub_eq_add_neg xy.1 xy.2).symm
  rwa [heq] at hcomp

/-- For an effective generating sequence $e$ on a Banach space $X$, the norm $x \mapsto \|x\|$ is
`(banachCauchyRep he.dense, cauchyRepReal)`-computable. -/
theorem isComputableMap_banachNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (he : IsEffectiveGeneratingSeq e) :
    IsComputableMap (banachCauchyRep he.dense) cauchyRepReal
      (((fun x : X ↦ ‖x‖) : X → ℝ) : X →. ℝ) := by
  obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp he.isComputableMap_norm
  have hm2 : Computable fun p : List ℕ × ℕ ↦ p.2 + 2 :=
    Computable.succ.comp (Computable.succ.comp Computable.snd)
  refine isComputableMap_real_of_req_val
    (req := fun _ m ↦ m + 3)
    (val := fun w m ↦ μ (w.getD (m + 2) 0) (m + 2))
    (R := fun p m ↦ μ (p (m + 2)) (m + 2))
    (Computable.succ.comp hm2).to₂
    (hμ.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst hm2) hm2).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ huv _ ↦ by rcases huv with ⟨_, rfl⟩; rw [List.getD_append _ _ _ _ (by omega)])
    (fun p m ↦ ⟨m + 3, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)
    fun p x hxp m ↦ ?_
  have h1 : |‖x‖ - ‖ratCombSeq e (p (m + 2))‖| ≤ ‖x - ratCombSeq e (p (m + 2))‖ :=
    abs_norm_sub_norm_le x (ratCombSeq e (p (m + 2)))
  have h2 := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hxp (m + 2)
  have h3 := hbnd (p (m + 2)) (m + 2)
  have htri : |‖x‖ - (μ (p (m + 2)) (m + 2) : ℝ)| ≤
      |‖x‖ - ‖ratCombSeq e (p (m + 2))‖| +
        |‖ratCombSeq e (p (m + 2))‖ - (μ (p (m + 2)) (m + 2) : ℝ)| := by
    have heq : ‖x‖ - (μ (p (m + 2)) (m + 2) : ℝ) =
        (‖x‖ - ‖ratCombSeq e (p (m + 2))‖) +
          (‖ratCombSeq e (p (m + 2))‖ - (μ (p (m + 2)) (m + 2) : ℝ)) := by ring
    rw [heq]; exact abs_add_le _ _
  refine htri.trans ((add_le_add (h1.trans h2) h3).trans_eq ?_)
  rw [show -(((m + 2 : ℕ) : ℤ)) = -((m : ℤ) + 1) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring

private def smulBound (q r : ℚ) : ℕ := q.num.natAbs + r.num.natAbs + 3

private lemma computable_smulBound : Computable₂ smulBound :=
  (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp Computable.fst))
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp Computable.snd)))
    (Computable.const 3)).to₂

private lemma add_three_le_two_pow_smulBound (q r : ℚ) :
    |(q : ℝ)| + |(r : ℝ)| + 3 ≤ (2 : ℝ) ^ smulBound q r := by
  have habs : ∀ t : ℚ, |(t : ℝ)| ≤ (t.num.natAbs : ℝ) := fun t ↦ by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
    exact div_le_self (by positivity) (by exact_mod_cast t.den_pos)
  have hnat : (smulBound q r : ℝ) ≤ (2 : ℝ) ^ smulBound q r := by
    exact_mod_cast Nat.lt_two_pow_self.le
  exact (show |(q : ℝ)| + |(r : ℝ)| + 3 ≤ (smulBound q r : ℝ) by
    dsimp only [smulBound]; push_cast; linarith [habs q, habs r]).trans hnat

/-- For an effective generating sequence $e$ on a Banach space $X$, scalar multiplication
$(\lambda, x) \mapsto \lambda \cdot x$ is
`(cauchyRepReal.prod (banachCauchyRep he.dense), banachCauchyRep he.dense)`-computable. -/
theorem isComputableMap_banachSMul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} (he : IsEffectiveGeneratingSeq e) :
    IsComputableMap (cauchyRepReal.prod (banachCauchyRep he.dense))
      (banachCauchyRep he.dense)
      (((fun lx : ℝ × X ↦ lx.1 • lx.2) : ℝ × X → X) : ℝ × X →. X) := by
  obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp he.isComputableMap_norm
  let km : List ℕ → ℕ → ℕ := fun w m ↦
    m + smulBound (Denumerable.ofNat ℚ (w.getD 0 0)) (μ (w.getD 1 0) 0) + 2
  have hq0 : Computable fun p : List ℕ × ℕ ↦ Denumerable.ofNat ℚ (p.1.getD 0 0) :=
    (Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
  have hr0 : Computable fun p : List ℕ × ℕ ↦ μ (p.1.getD 1 0) 0 :=
    hμ.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 1))
      (Computable.const 0)
  have h2km : Computable fun p : List ℕ × ℕ ↦ 2 * km p.1 p.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd (computable_smulBound.comp hq0 hr0))
      (Computable.const 2))
  have hreq : Computable₂ fun (w : List ℕ) (m : ℕ) ↦ 2 * km w m + 2 :=
    (Primrec.nat_add.to_comp.comp h2km (Computable.const 2)).to₂
  have hcode : Computable₂ fun (w : List ℕ) (m : ℕ) ↦
      codeSMul (w.getD (2 * km w m) 0) (w.getD (2 * km w m + 1) 0) :=
    (computable_codeSMul.comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst h2km)
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.succ.comp h2km))).to₂
  let kp : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦
    m + smulBound (Denumerable.ofNat ℚ (p 0)) (μ (p 1) 0) + 2
  have hkm_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄,
      u <+: v → 2 * km u m + 2 ≤ u.length → km v m = km u m := fun _ _ _ huv _ ↦ by
    rcases huv with ⟨_, rfl⟩; dsimp only [km]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  refine isComputableMap_banach_of_req_code
    (req := fun w m ↦ 2 * km w m + 2)
    (code := fun w m ↦ codeSMul (w.getD (2 * km w m) 0) (w.getD (2 * km w m + 1) 0))
    (C := fun p m ↦ codeSMul (fstStream p (kp p m)) (sndStream p (kp p m)))
    hreq hcode (fun u v m huv hle ↦ by rw [hkm_pref huv hle])
    (fun _ _ _ huv hle ↦ by
      rw [hkm_pref huv hle]; rcases huv with ⟨_, rfl⟩
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)])
    (fun p m ↦ by
      let n := 2 * kp p m + 2
      have hkm_eq : km (prefixWord p n) m = kp p m := by
        dsimp only [km, kp]
        rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]
      exact ⟨n, by simp [hkm_eq, n], by
        rw [hkm_eq, getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0,
          fstStream_apply, sndStream_apply]⟩)
    fun p lx hlx m ↦ ?_
  obtain ⟨hl, hx⟩ := Representation.mem_prod_iff.mp hlx
  rw [← fstStream_eq_evenSubseq] at hl; rw [← sndStream_eq_oddSubseq] at hx
  set q0 : ℚ := Denumerable.ofNat ℚ (fstStream p 0)
  set r0 : ℚ := μ (sndStream p 0) 0
  set B : ℕ := smulBound q0 r0
  have hkp : kp p m = m + B + 2 := by simp [kp, B, q0, r0]
  set k : ℕ := kp p m
  set qk : ℚ := Denumerable.ofNat ℚ (fstStream p k)
  set uk : X := ratCombSeq e (sndStream p k)
  have hB := add_three_le_two_pow_smulBound q0 r0
  have hl0 : |lx.1 - (q0 : ℝ)| ≤ 1 := by
    have h0 := abs_sub_ofNat_le_of_mem_cauchyRepReal hl 0
    rwa [Nat.cast_zero, neg_zero, zpow_zero] at h0
  have hlB : |lx.1| ≤ (2 : ℝ) ^ B := by
    have h1 : |lx.1| ≤ |lx.1 - (q0 : ℝ)| + |(q0 : ℝ)| := by
      simpa using abs_add_le (lx.1 - (q0 : ℝ)) (q0 : ℝ)
    linarith [abs_nonneg (r0 : ℝ)]
  have hu0_mu : |‖ratCombSeq e (sndStream p 0)‖ - (r0 : ℝ)| ≤ 1 := by
    have h0 := hbnd (sndStream p 0) 0
    rwa [Nat.cast_zero, neg_zero, zpow_zero] at h0
  have hu0_uk : ‖ratCombSeq e (sndStream p 0) - uk‖ ≤ 1 := by
    have h0 := isRapidCauchyBanach_iff.mp (mem_banachCauchyRep_iff.mp hx).1 (Nat.zero_le k)
    rwa [Nat.cast_zero, neg_zero, zpow_zero] at h0
  have hukB : ‖uk‖ ≤ (2 : ℝ) ^ B := by
    have h1 := norm_le_insert' uk (ratCombSeq e (sndStream p 0))
    rw [norm_sub_rev] at h1
    have h2 : ‖ratCombSeq e (sndStream p 0)‖ ≤ (r0 : ℝ) + 1 := by
      linarith [(abs_le.mp hu0_mu).2]
    have h3 : (r0 : ℝ) ≤ |(r0 : ℝ)| := le_abs_self _
    linarith [abs_nonneg (q0 : ℝ)]
  have hsplit : ‖lx.1 • lx.2 - ratCombSeq e (codeSMul (fstStream p k) (sndStream p k))‖ ≤
      |lx.1| * ‖lx.2 - uk‖ + |lx.1 - (qk : ℝ)| * ‖uk‖ := by
    rw [ratCombSeq_codeSMul]
    have heq : lx.1 • lx.2 - (qk : ℝ) • uk =
        lx.1 • (lx.2 - uk) + (lx.1 - (qk : ℝ)) • uk := by rw [smul_sub, sub_smul]; abel
    rw [heq]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs])
  have hterm1 := mul_le_mul hlB (norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hx k)
    (norm_nonneg _) (by positivity)
  have hterm2 := mul_le_mul (abs_sub_ofNat_le_of_mem_cauchyRepReal hl k) hukB
    (norm_nonneg _) (zpow_pos (by positivity) _).le
  refine hsplit.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  have hprod : (2 : ℝ) ^ B * (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    rw [← zpow_natCast (2 : ℝ) B, ← zpow_add₀ (by norm_num)]
    congr 1; have hk_eq : (k : ℤ) = (m : ℤ) + (B : ℤ) + 2 := by exact_mod_cast hkp
    omega
  rw [mul_comm ((2 : ℝ) ^ (-(k : ℤ))) ((2 : ℝ) ^ B), hprod,
    show -((m : ℤ) + 2) = -((m : ℤ) + 1) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring

private lemma computable_foldl_range {α σ : Type*} [Primcodable α] [Primcodable σ]
    {len : α → ℕ} {init : α → σ} {step : α → σ → ℕ → σ}
    (hlen : Computable len) (hinit : Computable init)
    (hstep : Computable fun p : α × (ℕ × σ) ↦ step p.1 p.2.2 p.2.1) :
    Computable fun a ↦ (List.range (len a)).foldl (step a) (init a) := by
  have hrec : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) (len a) :=
    Computable.nat_rec hlen hinit hstep.to₂
  refine hrec.of_eq fun a ↦ ?_
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ σ) (init a) (fun k acc ↦ step a acc k) n =
      (List.range n).foldl (step a) (init a) from this (len a)
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private def ratListBound : List ℚ → ℕ
  | [] => 0
  | q :: cs => q.num.natAbs + ratListBound cs

private lemma ratListBound_eq_foldl (c : List ℚ) :
    ratListBound c =
      (List.range c.length).foldl (fun acc k ↦ acc + (c.getD k 0).num.natAbs) 0 := by
  have haux : ∀ (cs : List ℚ) (acc : ℕ),
      acc + ratListBound cs =
        (List.range cs.length).foldl (fun a k ↦ a + (cs.getD k 0).num.natAbs) acc := by
    intro cs; induction cs with
    | nil => intro acc; simp [ratListBound]
    | cons q cs ih =>
      intro acc
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have h0 : (q :: cs).getD 0 0 = q := rfl
      have hsucc : ∀ x : ℕ, (q :: cs).getD (x + 1) 0 = cs.getD x 0 := fun _ ↦ rfl
      simp only [ratListBound, h0, hsucc, ← add_assoc, ih (acc + q.num.natAbs)]
  simpa using haux c 0

private lemma computable_ratListBound : Computable ratListBound := by
  have hstep : Computable fun p : List ℚ × (ℕ × ℕ) ↦
      p.2.2 + (p.1.getD p.2.1 0).num.natAbs :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp
        ((Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst
          (Computable.fst.comp Computable.snd))))
  exact (computable_foldl_range Computable.list_length (Computable.const 0) hstep).of_eq
    fun c ↦ (ratListBound_eq_foldl c).symm

private def approxCombCode (ψ : ℕ → ℕ → ℕ) (c : List ℚ) (ℓ : ℕ) : ℕ :=
  (List.range c.length).foldl
    (fun acc k ↦ codeAdd acc (codeSMul (encodeRatCode (c.getD k 0)) (ψ k ℓ)))
    codeZero

private lemma ratCombSeq_approxCombCode {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (f : ℕ → Y) (ψ : ℕ → ℕ → ℕ) (c : List ℚ) (ℓ : ℕ) :
    ratCombSeq f (approxCombCode ψ c ℓ) =
      evalRatComb (fun k ↦ ratCombSeq f (ψ k ℓ)) c := by
  have haux : ∀ (cs : List ℚ) (g : ℕ → ℕ) (acc : ℕ),
      ratCombSeq f ((List.range cs.length).foldl
        (fun a k ↦ codeAdd a (codeSMul (encodeRatCode (cs.getD k 0)) (g k))) acc) =
      ratCombSeq f acc + evalRatComb (fun k ↦ ratCombSeq f (g k)) cs := by
    intro cs; induction cs with
    | nil => intro g acc; simp
    | cons q cs ih =>
      intro g acc
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have h0 : (q :: cs).getD 0 0 = q := rfl
      have hsucc : ∀ x : ℕ, (q :: cs).getD (x + 1) 0 = cs.getD x 0 := fun _ ↦ rfl
      simp only [h0, hsucc]
      rw [ih (fun k ↦ g (k + 1)) (codeAdd acc (codeSMul (encodeRatCode q) (g 0))),
        ratCombSeq_codeAdd, ratCombSeq_codeSMul, ofNat_encodeRatCode, evalRatComb_cons, add_assoc]
  simpa [approxCombCode] using haux c (fun k ↦ ψ k ℓ) codeZero

private lemma computable_approxCombCode {ψ : ℕ → ℕ → ℕ} (hψ : Computable₂ ψ) :
    Computable₂ (approxCombCode ψ) := by
  have hstep : Computable fun p : (List ℚ × ℕ) × (ℕ × ℕ) ↦
      codeAdd p.2.2 (codeSMul (encodeRatCode (p.1.1.getD p.2.1 0)) (ψ p.2.1 p.1.2)) := by
    have hq : Computable fun p : (List ℚ × ℕ) × (ℕ × ℕ) ↦
        encodeRatCode (p.1.1.getD p.2.1 0) :=
      Computable.encode.comp ((Primrec.list_getD (0 : ℚ)).to_comp.comp
        (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
    have hψval : Computable fun p : (List ℚ × ℕ) × (ℕ × ℕ) ↦ ψ p.2.1 p.1.2 :=
      hψ.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst)
    exact computable_codeAdd.comp (Computable.snd.comp Computable.snd)
      (computable_codeSMul.comp hq hψval)
  exact Computable₂.mk (computable_foldl_range
    (Computable.list_length.comp Computable.fst) (Computable.const codeZero) hstep)

private lemma norm_evalRatComb_sub_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z w : ℕ → Y) (c : List ℚ) {δ : ℝ} (hzw : ∀ k : ℕ, ‖z k - w k‖ ≤ δ) :
    ‖evalRatComb z c - evalRatComb w c‖ ≤ (ratListBound c : ℝ) * δ := by
  induction c generalizing z w with
  | nil => simp [ratListBound]
  | cons q cs ih =>
    have heq : evalRatComb z (q :: cs) - evalRatComb w (q :: cs) =
        (q : ℝ) • (z 0 - w 0) +
          (evalRatComb (fun k ↦ z (k + 1)) cs - evalRatComb (fun k ↦ w (k + 1)) cs) := by
      simp only [evalRatComb_cons, smul_sub]; abel
    rw [heq]
    have h1 : ‖(q : ℝ) • (z 0 - w 0)‖ ≤ (q.num.natAbs : ℝ) * δ := by
      have habs : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
        rw [Rat.cast_def, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Int.natCast_natAbs,
          Int.cast_natCast]
        exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul habs (hzw 0) (norm_nonneg _) (by positivity)
    have h2 := ih (fun k ↦ z (k + 1)) (fun k ↦ w (k + 1)) (fun k ↦ hzw (k + 1))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    dsimp only [ratListBound]; push_cast; ring

/-- For any computable sequence $z : \mathbb{N} \to Y$ in a Banach space $Y$ with dense rational
span `hdense : Dense (ratLinearSpan f)`, the formal rational combination map
`ratCombSeq z : ℕ → Y` is `(Representation.natRep, banachCauchyRep hdense)`-computable. -/
theorem isComputableMap_ratCombSeq_of_seq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : ℕ → Y} (hdense : Dense (ratLinearSpan f)) {z : ℕ → Y}
    (hz : IsComputableMap Representation.natRep (banachCauchyRep hdense) (z : ℕ →. Y)) :
    IsComputableMap Representation.natRep (banachCauchyRep hdense)
      ((ratCombSeq z : ℕ → Y) : ℕ →. Y) := by
  obtain ⟨ψ, hψ, hmem⟩ := isComputableMap_natRep_iff.mp hz
  let d : ℕ → ℕ → ℕ := fun m n ↦
    let c := Denumerable.ofNat (List ℚ) m
    approxCombCode ψ c (n + ratListBound c + 1)
  have hd_comp : Computable₂ d := by
    have hc : Computable fun mn : ℕ × ℕ ↦ Denumerable.ofNat (List ℚ) mn.1 :=
      (Computable.ofNat (List ℚ)).comp Computable.fst
    have hℓ : Computable fun mn : ℕ × ℕ ↦
        mn.2 + ratListBound (Denumerable.ofNat (List ℚ) mn.1) + 1 :=
      Computable.succ.comp (Primrec.nat_add.to_comp.comp Computable.snd
        (computable_ratListBound.comp hc))
    exact Computable₂.mk ((computable_approxCombCode hψ).comp hc hℓ)
  refine isComputableMap_natRep_iff.mpr ⟨d, hd_comp, fun m ↦ ?_⟩
  refine mem_banachCauchyRep_of_norm_sub_le fun n ↦ ?_
  set c := Denumerable.ofNat (List ℚ) m
  set C := ratListBound c
  set ℓ := n + C + 1
  have hcode : ratCombSeq f (d m n) = evalRatComb (fun k ↦ ratCombSeq f (ψ k ℓ)) c :=
    ratCombSeq_approxCombCode f ψ c ℓ
  rw [ratCombSeq_def, hcode]
  have herr := norm_evalRatComb_sub_le z (fun k ↦ ratCombSeq f (ψ k ℓ)) c
    (fun k ↦ norm_sub_ratCombSeq_le_of_mem_banachCauchyRep (hmem k) ℓ)
  have hC : (C : ℝ) ≤ (2 : ℝ) ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
  have hprod : (2 : ℝ) ^ C * (2 : ℝ) ^ (-(ℓ : ℤ)) = (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
    rw [← zpow_natCast (2 : ℝ) C, ← zpow_add₀ (by norm_num)]
    congr 1; have hℓ_eq : (ℓ : ℤ) = (n : ℤ) + (C : ℤ) + 1 := by dsimp only [ℓ]; omega
    omega
  exact herr.trans
    ((mul_le_mul_of_nonneg_right hC (zpow_pos (by positivity) _).le).trans_eq hprod)

/-- For an effective generating sequence $f$ on a Banach space $Y$ and any computable sequence
$z : \mathbb{N} \to Y$, the norm sequence $m \mapsto \|\mathrm{ratCombSeq}\,z\,m\|$ is
`(Representation.natRep, cauchyRepReal)`-computable. -/
theorem isComputableMap_norm_ratCombSeq_of_seq {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {f : ℕ → Y} (hf : IsEffectiveGeneratingSeq f)
    {z : ℕ → Y}
    (hz : IsComputableMap Representation.natRep (banachCauchyRep hf.dense) (z : ℕ →. Y)) :
    IsComputableMap Representation.natRep cauchyRepReal
      ((fun m : ℕ ↦ ‖ratCombSeq z m‖) : ℕ →. ℝ) :=
  (isComputableMap_banachNorm hf).comp_total (isComputableMap_ratCombSeq_of_seq hf.dense hz)

end ComputableOperations

/-! ### Non-vacuity, computable equivalence on $\mathbb{R}$, and separation witnesses -/

section RealWitnesses

private def ratListSum (c : List ℚ) : ℚ :=
  (List.range c.length).foldl (fun acc k ↦ acc + c.getD k 0) 0

private lemma ratListSum_eq_sum (c : List ℚ) : ratListSum c = c.sum := by
  have haux : ∀ (cs : List ℚ) (acc : ℚ),
      (List.range cs.length).foldl (fun a k ↦ a + cs.getD k 0) acc = acc + cs.sum := by
    intro cs; induction cs with
    | nil => intro acc; rw [List.sum_nil, add_zero]; rfl
    | cons q cs ih =>
      intro acc
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      have h0 : (q :: cs).getD 0 0 = q := rfl
      have hsucc : ∀ x : ℕ, (q :: cs).getD (x + 1) 0 = cs.getD x 0 := fun _ ↦ rfl
      simp only [h0, hsucc]
      rw [ih (acc + q), List.sum_cons, add_assoc]
  simpa only [ratListSum, zero_add] using haux c 0

private lemma computable_ratListSum : Computable ratListSum := by
  have hstep : Computable fun p : List ℚ × (ℕ × ℚ) ↦ p.2.2 + p.1.getD p.2.1 0 :=
    computable_rat_add.comp (Computable.snd.comp Computable.snd)
      ((Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd))
  exact computable_foldl_range Computable.list_length (Computable.const (0 : ℚ)) hstep

private lemma dense_ratLinearSpan_const_of_ne_zero {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Dense (ratLinearSpan fun _ : ℕ ↦ x₀) := by
  intro y; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (x := y / x₀ - ε / (2 * |x₀|))
    (y := y / x₀ + ε / (2 * |x₀|)) (by
      have hpos : 0 < ε / (2 * |x₀|) := div_pos hε (mul_pos (by norm_num) (abs_pos.mpr hx₀))
      linarith)
  refine ⟨(q : ℝ) * x₀, mem_ratLinearSpan_iff.mpr ⟨[q], by simp⟩, ?_⟩
  rw [Real.dist_eq]
  have habs_q : |y / x₀ - (q : ℝ)| < ε / (2 * |x₀|) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have heq : y - (q : ℝ) * x₀ = (y / x₀ - (q : ℝ)) * x₀ := by field_simp
  rw [heq, abs_mul]
  have hlt := mul_lt_mul_of_pos_right habs_q (abs_pos.mpr hx₀)
  have hsimp : ε / (2 * |x₀|) * |x₀| = ε / 2 := by
    have hne : |x₀| ≠ 0 := abs_ne_zero.mpr hx₀
    field_simp
  linarith

/-- Positive non-vacuity witness on $\mathbb{R}$: the constant-$1$ sequence `fun _ ↦ (1 : ℝ)` is
an effective generating sequence. -/
theorem isEffectiveGeneratingSeq_const_one :
    IsEffectiveGeneratingSeq (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine isEffectiveGeneratingSeq_iff.mpr ⟨dense_ratLinearSpan_const_of_ne_zero one_ne_zero, ?_⟩
  refine isComputableMap_nat_cauchyRepReal_iff.mpr
    ⟨fun m _ ↦ |ratListSum (Denumerable.ofNat (List ℚ) m)|,
      (computable_rat_abs.comp (computable_ratListSum.comp ((Computable.ofNat (List ℚ)).comp
        Computable.fst))).to₂, fun m _ ↦ ?_⟩
  rw [ratCombSeq_def, evalRatComb_const_seq, ← ratListSum_eq_sum, smul_eq_mul, mul_one,
    Real.norm_eq_abs, Rat.cast_abs, sub_self, abs_zero]
  exact (zpow_pos (by positivity) _).le

/-- On $\mathbb{R}$, the Banach Cauchy representation induced by `fun _ ↦ (1 : ℝ)` is computably
equivalent to `cauchyRepReal`. -/
theorem computablyEquiv_banachCauchyRep_const_one :
    (banachCauchyRep isEffectiveGeneratingSeq_const_one.dense).ComputablyEquiv cauchyRepReal := by
  have hid_eq : PFun.id ℝ = (((fun x : ℝ ↦ x) : ℝ → ℝ) : ℝ →. ℝ) := by
    ext x y; simp [eq_comm]
  refine Representation.computablyEquiv_iff.mpr ⟨?_, ?_⟩
  · rw [hid_eq]
    refine isComputableMap_real_of_req_val
      (req := fun _ m ↦ m + 2)
      (val := fun w m ↦ ratListSum (Denumerable.ofNat (List ℚ) (w.getD (m + 1) 0)))
      (R := fun p m ↦ ratListSum (Denumerable.ofNat (List ℚ) (p (m + 1))))
      (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂
      (computable_ratListSum.comp ((Computable.ofNat (List ℚ)).comp
        ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
          (Computable.succ.comp Computable.snd)))).to₂
      (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ huv _ ↦ by rcases huv with ⟨_, rfl⟩; rw [List.getD_append _ _ _ _ (by omega)])
      (fun p m ↦ ⟨m + 2, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)
      fun p x hxp m ↦ ?_
    have hb := norm_sub_ratCombSeq_le_of_mem_banachCauchyRep hxp (m + 1)
    simpa [ratCombSeq_def, evalRatComb_const_seq, ← ratListSum_eq_sum, Real.norm_eq_abs,
      Nat.cast_add, Nat.cast_one] using hb
  · rw [hid_eq]
    have hcode : Computable fun p : List ℕ × ℕ ↦
        @Encodable.encode (List ℚ) Primcodable.toEncodable
          [Denumerable.ofNat ℚ (p.1.getD (p.2 + 1) 0)] :=
      Computable.encode.comp (Computable.list_cons.comp
        ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
          (Computable.succ.comp Computable.snd)))
        (Computable.const []))
    refine isComputableMap_banach_of_req_code
      (req := fun _ m ↦ m + 2)
      (code := fun w m ↦ @Encodable.encode (List ℚ) Primcodable.toEncodable
        [Denumerable.ofNat ℚ (w.getD (m + 1) 0)])
      (C := fun p m ↦ @Encodable.encode (List ℚ) Primcodable.toEncodable
        [Denumerable.ofNat ℚ (p (m + 1))])
      (Computable.succ.comp (Computable.succ.comp Computable.snd)).to₂
      hcode.to₂
      (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ huv _ ↦ by rcases huv with ⟨_, rfl⟩; rw [List.getD_append _ _ _ _ (by omega)])
      (fun p m ↦ ⟨m + 2, le_rfl, by rw [getD_prefixWord p (by omega) 0]⟩)
      fun p x hxp m ↦ ?_
    have hb := abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 1)
    rw [ratCombSeq_def, ofNat_encode_ratList, evalRatComb_cons, evalRatComb_nil,
      smul_eq_mul, mul_one, add_zero, Real.norm_eq_abs]
    simpa [Nat.cast_add, Nat.cast_one] using hb

/-- Negative non-tautology witness on $\mathbb{R}$ (failure of density): `fun _ ↦ (0 : ℝ)` is
not an effective generating sequence. -/
theorem not_isEffectiveGeneratingSeq_const_zero :
    ¬ IsEffectiveGeneratingSeq (fun _ : ℕ ↦ (0 : ℝ)) := by
  intro he
  obtain ⟨u, hu_mem, hu_dist⟩ := Metric.mem_closure_iff.mp (he.dense (1 : ℝ)) 1 zero_lt_one
  obtain ⟨c, rfl⟩ := mem_ratLinearSpan_iff.mp hu_mem
  rw [evalRatComb_zero_seq, dist_zero_right, Real.norm_eq_abs] at hu_dist
  norm_num at hu_dist

/-- Negative non-tautology witness on $\mathbb{R}$ (norm non-computability despite density): there
exists a sequence in $\mathbb{R}$ with dense rational linear span that is not an effective
generating sequence. -/
theorem exists_dense_not_isEffectiveGeneratingSeq_real :
    ∃ e : ℕ → ℝ, Dense (ratLinearSpan e) ∧ ¬ IsEffectiveGeneratingSeq e := by
  obtain ⟨y, hy⟩ := exists_not_isComputablePoint_cauchyRepReal
  have hy_ne : y ≠ 0 := by
    rintro rfl
    exact hy (by simpa using isComputablePoint_cauchyRepReal_rat 0)
  have habs_not : ¬ cauchyRepReal.IsComputablePoint |y| := by
    rcases le_or_gt 0 y with hy0 | hy0
    · rwa [abs_of_nonneg hy0]
    · rw [abs_of_neg hy0]
      intro hneg
      have hy_eq : -(-y) = y := neg_neg y
      exact hy (hy_eq ▸ isComputableMap_realNeg.isComputablePoint_apply hneg)
  refine ⟨fun _ ↦ y, dense_ratLinearSpan_const_of_ne_zero hy_ne, fun he ↦ habs_not ?_⟩
  have hpt := he.isComputableMap_norm.isComputablePoint_apply
    (Representation.isComputablePoint_natRep (codeBasis 0))
  rwa [ratCombSeq_codeBasis, Real.norm_eq_abs] at hpt

/-- Positive non-vacuity witness for `IsRapidCauchyBanach` on $\mathbb{R}$. -/
theorem exists_isRapidCauchyBanach_real :
    ∃ p : ℕ → ℕ, IsRapidCauchyBanach (fun _ : ℕ ↦ (1 : ℝ)) p :=
  ⟨fun _ ↦ codeZero, isRapidCauchyBanach_iff.mpr fun _ _ _ ↦ by simp⟩

/-- Negative non-tautology witness for `IsRapidCauchyBanach` on $\mathbb{R}$. -/
theorem exists_not_isRapidCauchyBanach_real :
    ∃ p : ℕ → ℕ, ¬ IsRapidCauchyBanach (fun _ : ℕ ↦ (1 : ℝ)) p := by
  let p : ℕ → ℕ := fun m ↦
    if m = 0 then @Encodable.encode (List ℚ) Primcodable.toEncodable []
    else @Encodable.encode (List ℚ) Primcodable.toEncodable [2]
  refine ⟨p, fun hp ↦ ?_⟩
  have h01 := isRapidCauchyBanach_iff.mp hp (Nat.zero_le 1)
  simp only [p, ↓reduceIte, Nat.one_ne_zero, ratCombSeq_def, ofNat_encode_ratList,
    evalRatComb_nil, evalRatComb_cons, Rat.cast_ofNat, smul_eq_mul, mul_one, add_zero, zero_sub,
    norm_neg, Real.norm_eq_abs] at h01
  norm_num at h01

end RealWitnesses

end Computability
