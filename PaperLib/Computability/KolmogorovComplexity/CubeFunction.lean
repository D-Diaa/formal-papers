module

public import PaperLib.Computability.KolmogorovComplexity.Function
public import PaperLib.Computability.ComputableAnalysis.OracleReal
public import TauCeti.Computability.SingleOracle.Universal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.List.GetD

/-!
# Type-2 Kolmogorov Complexity on the Unit Cube

This module develops Type-2 prefix-free Kolmogorov complexity for real-valued functions
`f : Computability.unitCube d → ℝ` on the $d$-dimensional unit cube $[0, 1]^d$:

- Unit cube geometry (`Computability.unitCube`, `Computability.isCompact_unitCube`,
  `Computability.convex_unitCube`, `Computability.dist_le_sqrt_of_mem_unitCube`), rational cube
  oracles (`Computability.IsCubeRatOracle`), Type-2 cube computability
  (`Computability.ComputesCubeWithCode`, `Computability.IsType2CubeComputable`), and Type-2 cube
  complexity (`Computability.type2CubeComplexityWRT`, `Computability.type2CubeComplexity`),
  including machine invariance, sublevel bounds, parametric oracle-evaluator upper bounds, and
  the continuity obstruction showing that the threshold step function $\mathbf{1}_{x > 1/2}$ is
  not Type-2 computable (`Computability.not_isType2CubeComputable_step`,
  `Computability.exists_not_isType2CubeComputable`).

## Main declarations

- `Computability.unitCube`, `Computability.isCompact_unitCube`, `Computability.convex_unitCube`,
  `Computability.dist_le_sqrt_of_mem_unitCube`, `Computability.toEuclideanRat`,
  `Computability.IsCubeRatOracle`, `Computability.exists_isCubeRatOracle`,
  `Computability.encodeCubeOracle`, `Computability.constCode`,
  `Computability.ComputesCubeWithCode`, `Computability.IsType2CubeComputable`,
  `Computability.not_isType2CubeComputable_step`, `Computability.exists_not_isType2CubeComputable`,
  `Computability.Type2ComputesCubeOn`, `Computability.type2CubeComplexityWRT`,
  `Computability.type2CubeComplexity`, `Computability.type2CubeComplexityWRT_invariance`,
  `Computability.type2CubeComplexity_lt_top_iff`, `Computability.finite_type2CubeComplexity_le`,
  `Computability.natCard_type2CubeComplexity_le`,
  `Computability.exists_const_type2CubeComplexity_le_of_oracle_eval`.
-/

@[expose] public section

namespace Computability

open Encodable Denumerable InformationTheory Weihrauch
open scoped Topology

section PrivateHelpers

private noncomputable def progComplexityOf (P : List Bool → Prop) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : P p), (p.length : ℕ∞)

private lemma progComplexityOf_le {P : List Bool → Prop} {p : List Bool} (hp : P p) :
    progComplexityOf P ≤ p.length := iInf_le_of_le p (iInf_le _ hp)

private lemma progComplexityOf_lt_top_iff {P : List Bool → Prop} :
    progComplexityOf P < ⊤ ↔ ∃ p : List Bool, P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (progComplexityOf_le hp).trans_lt (ENat.natCast_lt_top _)⟩
  by_contra hnp
  push Not at hnp
  have htop : progComplexityOf P = ⊤ := by
    simp only [progComplexityOf, iInf_eq_top]
    intro p hp
    exact (hnp p hp).elim
  exact (lt_irrefl ⊤ (htop ▸ h)).elim

private lemma exists_prog_of_progComplexityOf_lt_top {P : List Bool → Prop}
    (h : progComplexityOf P < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = progComplexityOf P ∧ P p := by
  classical
  have hex : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ P p := by
    obtain ⟨p, hp⟩ := progComplexityOf_lt_top_iff.mp h
    exact ⟨p.length, p, rfl, hp⟩
  let m := Nat.find hex
  obtain ⟨p, hlen, hp⟩ := Nat.find_spec hex
  refine ⟨p, le_antisymm ?_ (progComplexityOf_le hp), hp⟩
  rw [hlen]
  refine le_iInf fun q ↦ le_iInf fun hq ↦ Nat.cast_le.mpr ?_
  exact Nat.find_min' hex ⟨q, rfl, hq⟩

private lemma progComplexityOf_le_iff {P : List Bool → Prop} {k : ℕ} :
    progComplexityOf P ≤ k ↔ ∃ p : List Bool, p.length ≤ k ∧ P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hp⟩ ↦ (progComplexityOf_le hp).trans (Nat.cast_le.mpr hlen)⟩
  obtain ⟨p, hlen, hp⟩ :=
    exists_prog_of_progComplexityOf_lt_top (h.trans_lt (ENat.natCast_lt_top k))
  exact ⟨p, Nat.cast_le.mp (hlen.trans_le h), hp⟩

private lemma progComplexityOf_le_add_of_sim {P₁ P₂ : List Bool → Prop} {c : ℕ}
    (h : ∀ p : List Bool, P₂ p → ∃ q : List Bool, q.length ≤ p.length + c ∧ P₁ q) :
    progComplexityOf P₁ ≤ progComplexityOf P₂ + c := by
  by_cases htop : progComplexityOf P₂ = ⊤
  · simp [htop]
  · obtain ⟨p, hlen, hp⟩ := exists_prog_of_progComplexityOf_lt_top (lt_top_iff_ne_top.mpr htop)
    obtain ⟨q, hqlen, hq⟩ := h p hp
    calc progComplexityOf P₁ ≤ (q.length : ℕ∞) := progComplexityOf_le hq
      _ ≤ ((p.length + c : ℕ) : ℕ∞) := Nat.cast_le.mpr hqlen
      _ = (p.length : ℕ∞) + c := Nat.cast_add p.length c
      _ = progComplexityOf P₂ + c := by rw [hlen]

private lemma finite_and_natCard_sublevel {ι : Type*} (s : Set ι) (k : ℕ)
    {P : ι → List Bool → Prop} {S : Set (List Bool)} (hS : IsPrefixFree S)
    (hs : ∀ x ∈ s, ∃ p : List Bool, p.length ≤ k ∧ P x p)
    (hdom : ∀ x p, P x p → p ∈ S)
    (huniq : ∀ p x₁ x₂, P x₁ p → P x₂ p → x₁ = x₂) :
    s.Finite ∧ Nat.card s ≤ 2 ^ k := by
  classical
  have hfinT : Finite {p : List Bool | p ∈ S ∧ p.length ≤ k} :=
    (finite_mem_and_length_le S k).to_subtype
  let f : s → {p : List Bool | p ∈ S ∧ p.length ≤ k} := fun x ↦
    ⟨Classical.choose (hs x.1 x.2),
      ⟨hdom x.1 _ (Classical.choose_spec (hs x.1 x.2)).2,
       (Classical.choose_spec (hs x.1 x.2)).1⟩⟩
  have hinj : Function.Injective f := fun x₁ x₂ heq ↦ by
    have hp_eq : Classical.choose (hs x₁.1 x₁.2) = Classical.choose (hs x₂.1 x₂.2) :=
      Subtype.ext_iff.mp heq
    have h₁ := (Classical.choose_spec (hs x₁.1 x₁.2)).2
    have h₂ := (Classical.choose_spec (hs x₂.1 x₂.2)).2
    rw [hp_eq] at h₁; exact Subtype.ext (huniq _ x₁.1 x₂.1 h₁ h₂)
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj),
    (Nat.card_le_card_of_injective f hinj).trans (hS.natCard_length_le k)⟩

private lemma two_pow_le_two_pow_succ_sub_one (k : ℕ) : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega

private def decodeD (α : Type*) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (Encodable.decode (α := α) n).getD default

private lemma computable_decodeD (α : Type*) [Primcodable α] [Inhabited α] :
    Computable (decodeD α) := Computable.option_getD Computable.decode (Computable.const default)

@[simp] private lemma decodeD_encode {α : Type*} [Primcodable α] [Inhabited α] (x : α) :
    decodeD α (Encodable.encode x) = x := by simp [decodeD]

private def encodeRatRaw (q : ℚ) : ℕ :=
  Nat.pair (@Encodable.encode ℤ Int.encodable q.num) q.den

private lemma encodeRatRaw_eq_encode (q : ℚ) :
    encodeRatRaw q = @Encodable.encode ℚ Rat.instEncodable q := rfl

private lemma computable_encodeRatRaw : Computable encodeRatRaw :=
  Primrec₂.natPair.to_comp.comp (Computable.encode.comp computable_rat_num) computable_rat_den

private def decodeRatRaw (n : ℕ) : ℚ := Rat.divInt (decodeD ℤ n.unpair.1) (n.unpair.2 : ℤ)

private lemma computable_decodeRatRaw : Computable decodeRatRaw :=
  computable_divInt.comp ((computable_decodeD ℤ).comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))

@[simp] private lemma decodeRatRaw_encode (q : ℚ) :
    decodeRatRaw (@Encodable.encode ℚ Rat.instEncodable q) = q := by
  rw [← encodeRatRaw_eq_encode, decodeRatRaw, encodeRatRaw, Nat.unpair_pair, decodeD_encode]
  exact Rat.num_divInt_den q

private def encodeRatListRaw (qs : List ℚ) : ℕ := Encodable.encode (qs.map encodeRatRaw)

private lemma encodeRatListRaw_eq_encode (qs : List ℚ) :
    encodeRatListRaw qs =
      @Encodable.encode (List ℚ) (@List.encodable ℚ Rat.instEncodable) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [encodeRatListRaw, List.map_cons, Encodable.encode_list_cons,
      encodeRatRaw_eq_encode, Encodable.encode_nat] at ih ⊢
    rw [ih]

private def decodeRatListRaw (n : ℕ) : List ℚ := (decodeD (List ℕ) n).map decodeRatRaw

private lemma computable_decodeRatListRaw : Computable decodeRatListRaw :=
  Computable.list_map (computable_decodeD (List ℕ))
    (computable_decodeRatRaw.comp Computable.snd).to₂

@[simp] private lemma decodeRatListRaw_encode (qs : List ℚ) :
    decodeRatListRaw
      (@Encodable.encode (List ℚ) (@List.encodable ℚ Rat.instEncodable) qs) = qs := by
  rw [← encodeRatListRaw_eq_encode, decodeRatListRaw, encodeRatListRaw, decodeD_encode,
    List.map_map]
  simp [Function.comp_def, encodeRatRaw_eq_encode]

private lemma part_some_bind_pfun (f : ℕ → ℕ) (a : ℕ) :
    (Part.some a >>= (f : ℕ →. ℕ)) = Part.some (f a) :=
  Part.bind_some a (fun x ↦ Part.some (f x))

private lemma exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ O x,
      TauCeti.Oracle.Single.Code.eval O c x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun O x ↦ by rw [hc O]; rfl⟩

private lemma exists_const_prefixComplexity_pairStrings (e : ℕ) :
    ∃ c : ℕ, ∀ w : List Bool, ∃ p : List Bool,
      p.length ≤ w.length + 2 * Nat.log 2 w.length + c ∧
        pairStrings (natAsString e) w ∈ univPrefixMachine p [] := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le
    (primrec_pairStrings.to_comp.comp ((Computable.const (natAsString e)).pair Computable.id))
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₁ + c₂, fun w ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity (pairStrings (natAsString e) w)
  have hlog : Nat.log2 w.length = Nat.log 2 w.length := Nat.log2_eq_log_two
  have hbd₁ := hc₁ w; simp only [id_eq] at hbd₁; have hbd₂ := hc₂ w; rw [hlog] at hbd₂
  exact ⟨p, by omega, hp⟩

private lemma tendsto_two_zpow_neg_nat :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma eq_of_abs_sub_lt_two_zpow {a b : ℝ}
    (h : ∀ k : ℕ, |a - b| < (2 : ℝ) ^ (-(k : ℤ))) : a = b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto tendsto_two_zpow_neg_nat (Filter.Eventually.of_forall fun k ↦ (h k).le)))

private lemma nat_bits_step (n : ℕ) :
    n.bits = if n = 0 then [] else decide (n % 2 = 1) :: (n / 2).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m h _ =>
    rw [Nat.bits_append_bit m b h]
    cases b
    · have hm0 : m ≠ 0 := fun hm ↦ by subst hm; exact absurd (h rfl) (by decide)
      simp [Nat.bit, hm0]
    · change true :: m.bits = if 2 * m + 1 = 0 then [] else
        decide ((2 * m + 1) % 2 = 1) :: ((2 * m + 1) / 2).bits
      rw [ite_eq_right_iff.mpr (by omega), decide_eq_true (by omega),
        show (2 * m + 1) / 2 = m by omega]

private lemma primrec_nat_bits : Primrec Nat.bits := by
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ n.bits)
    (g := fun _ L ↦
      some (if L.length = 0 then [] else decide (L.length % 2 = 1) :: L.getD (L.length / 2) []))
    (Primrec.option_some.comp (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const [])
      (Primrec.list_cons.comp
        (Primrec.eq.decide.comp
          (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
          (Primrec.const 1))
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))))))
    (fun _ n ↦ by
      simp only [List.length_map, List.length_range]
      by_cases hn : n = 0
      · simp [hn]
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) one_lt_two
        have hget : ((List.range n).map Nat.bits).getD (n / 2) [] = (n / 2).bits := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]; simp
        rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), hget, Option.some.injEq,
          nat_bits_step n, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)])
  exact hrec.comp (Primrec.const ()) Primrec.id

end PrivateHelpers

/-! ### Unit Cube Geometry and Type-2 Cube Complexity -/

section UnitCubeAndType2

/-- The $d$-dimensional unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =] lemma mem_unitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
        Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCube, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hx⟩ ↦ hx ▸ hy⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous

theorem bornology_isBounded_unitCube (d : ℕ) : Bornology.IsBounded (unitCube d) :=
  (isCompact_unitCube d).isBounded

theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- Any two points in `Computability.unitCube d` have Euclidean distance at most `√d`. -/
theorem dist_le_sqrt_of_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) : dist x y ≤ Real.sqrt d := by
  rw [dist_eq_norm]; refine Real.le_sqrt_of_sq_le ?_; rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : Fin d, (x - y) i ^ 2 ≤ 1 := fun i ↦ by
    have h1 := (hx i).1; have h2 := (hx i).2; have h3 := (hy i).1; have h4 := (hy i).2
    have habs : |(x - y) i| ≤ 1 := by rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
    nlinarith [sq_abs ((x - y) i), abs_nonneg ((x - y) i)]
  calc ∑ i : Fin d, (x - y) i ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = d := by simp

/-- Embedding of rational vectors `Fin d → ℚ` into `EuclideanSpace ℝ (Fin d)`. -/
def toEuclideanRat (d : ℕ) (q : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ))

lemma toEuclideanRat_def (d : ℕ) (q : Fin d → ℚ) :
    toEuclideanRat d q = WithLp.toLp 2 (fun i ↦ (q i : ℝ)) := rfl

@[simp, grind =] lemma toEuclideanRat_apply (d : ℕ) (q : Fin d → ℚ) (i : Fin d) :
    toEuclideanRat d q i = (q i : ℝ) := rfl

/-- Rational approximation oracle `φ : ℕ → (Fin d → ℚ)` for `x` with error `< 2 ^ (-n)`. -/
def IsCubeRatOracle (d : ℕ) (φ : ℕ → (Fin d → ℚ)) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ n : ℕ, ‖x - toEuclideanRat d (φ n)‖ < (2 : ℝ) ^ (-(n : ℤ))

lemma isCubeRatOracle_def (d : ℕ) (φ : ℕ → (Fin d → ℚ)) (x : EuclideanSpace ℝ (Fin d)) :
    IsCubeRatOracle d φ x = (∀ n : ℕ, ‖x - toEuclideanRat d (φ n)‖ < (2 : ℝ) ^ (-(n : ℤ))) := rfl

@[simp, grind =]
lemma isCubeRatOracle_iff {d : ℕ} {φ : ℕ → (Fin d → ℚ)} {x : EuclideanSpace ℝ (Fin d)} :
    IsCubeRatOracle d φ x ↔ ∀ n : ℕ, ‖x - toEuclideanRat d (φ n)‖ < (2 : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

private lemma euclidean_norm_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hnonneg : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← abs_of_nonneg (norm_nonneg v), ← abs_of_nonneg hnonneg,
    ← sq_le_sq, EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- Every point `x : EuclideanSpace ℝ (Fin d)` admits a rational approximation oracle. -/
theorem exists_isCubeRatOracle (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ φ : ℕ → (Fin d → ℚ), IsCubeRatOracle d φ x := by
  classical
  have hcoord : ∀ i : Fin d, ∃ ψ : ℕ → ℚ,
      ∀ m : ℕ, |(ψ m : ℝ) - x i| < (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
    fun i ↦ let ⟨ψ, _, hψ⟩ := exists_isDyadicOracle_half (x i); ⟨ψ, hψ⟩
  refine ⟨fun n i ↦ Classical.choose (hcoord i) (n + d), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : x - toEuclideanRat 0 (fun i ↦ Classical.choose (hcoord i) (n + 0)) = 0 := by
      ext i; exact Fin.elim0 i
    rw [hzero, norm_zero]; positivity
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |(x - toEuclideanRat d (fun j ↦ Classical.choose (hcoord j) (n + d))) i| <
          (2 : ℝ) ^ (-(((n + d : ℕ) : ℤ) + 1)) := fun i _ ↦ by
      rw [PiLp.sub_apply, toEuclideanRat_apply, abs_sub_comm]
      exact Classical.choose_spec (hcoord i) (n + d)
    have hsum_lt :
        ∑ i : Fin d, |(x - toEuclideanRat d (fun j ↦ Classical.choose (hcoord j) (n + d))) i| <
          (d : ℝ) * (2 : ℝ) ^ (-(((n + d : ℕ) : ℤ) + 1)) := by
      simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hterm
    have hd_lt : (d : ℝ) < (2 : ℝ) ^ (d + 1) := by
      exact_mod_cast Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two (by omega))
    have hpow_eq : (2 : ℝ) ^ (-(((n + d : ℕ) : ℤ) + 1)) =
        ((2 : ℝ) ^ (d + 1))⁻¹ * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega
    refine (euclidean_norm_le_sum_abs _).trans_lt (hsum_lt.trans ?_)
    rw [hpow_eq, ← mul_assoc]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hlt1 : (d : ℝ) * ((2 : ℝ) ^ (d + 1))⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; exact hd_lt
    nlinarith

theorem exists_isCubeRatOracle_unitCube (d : ℕ) :
    ∃ x ∈ unitCube d, ∃ φ : ℕ → (Fin d → ℚ), IsCubeRatOracle d φ x :=
  let ⟨x, hx⟩ := unitCube_nonempty d; let ⟨φ, hφ⟩ := exists_isCubeRatOracle d x; ⟨x, hx, φ, hφ⟩

theorem exists_not_isCubeRatOracle :
    ∃ (φ : ℕ → (Fin 1 → ℚ)) (x : EuclideanSpace ℝ (Fin 1)), ¬ IsCubeRatOracle 1 φ x := by
  refine ⟨fun _ _ ↦ 0, WithLp.toLp 2 (fun _ ↦ (2 : ℝ)), fun h ↦ ?_⟩
  have h0 := h 0
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) - toEuclideanRat 1 (fun _ ↦ 0)‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [toEuclideanRat]
  rw [hnorm] at h0; norm_num at h0

/-- Encodes a rational cube oracle `φ : ℕ → (Fin d → ℚ)` as an oracle `ℕ → ℕ`. -/
def encodeCubeOracle (d : ℕ) (φ : ℕ → (Fin d → ℚ)) : ℕ → ℕ :=
  fun n ↦ Encodable.encode (List.ofFn (φ n))

lemma encodeCubeOracle_def (d : ℕ) (φ : ℕ → (Fin d → ℚ)) :
    encodeCubeOracle d φ = fun n ↦ Encodable.encode (List.ofFn (φ n)) := rfl

@[simp, grind =] lemma encodeCubeOracle_apply (d : ℕ) (φ : ℕ → (Fin d → ℚ)) (n : ℕ) :
    encodeCubeOracle d φ n = Encodable.encode (List.ofFn (φ n)) := rfl

/-- Query-free single-oracle program returning the constant natural number `n`. -/
def constCode : ℕ → TauCeti.Oracle.Single.Code
  | 0 => .zero
  | n + 1 => .comp .succ (constCode n)

@[simp]
lemma eval_constCode (O : ℕ →. ℕ) (n x : ℕ) :
    TauCeti.Oracle.Single.Code.eval O (constCode n) x = Part.some n := by
  induction n with
  | zero => simp [constCode]
  | succ n ih =>
    have hsucc : TauCeti.Oracle.Single.Code.eval O .succ = fun m ↦ Part.some (m + 1) :=
      funext (TauCeti.Oracle.Single.Code.eval_succ (O := O))
    rw [constCode, TauCeti.Oracle.Single.Code.eval_comp, ih, hsucc]
    exact Part.bind_some n (fun m ↦ Part.some (m + 1))

private lemma isQueryFree_constCode (n : ℕ) :
    PaperLib.Oracle.Single.Code.IsQueryFree (constCode n) := by
  induction n with
  | zero => exact PaperLib.Oracle.Single.Code.isQueryFree_zero
  | succ n ih =>
    exact PaperLib.Oracle.Single.Code.isQueryFree_comp.mpr
      ⟨PaperLib.Oracle.Single.Code.isQueryFree_succ, ih⟩

private lemma mem_eval_curried_code {O : ℕ →. ℕ} {cMain : TauCeti.Oracle.Single.Code}
    {w : List Bool} {k y : ℕ}
    (h : TauCeti.Oracle.Single.Code.eval O cMain (Nat.pair (Encodable.encode w) k) = Part.some y) :
    y ∈ ((Denumerable.ofNat TauCeti.Oracle.Single.Code (Encodable.encode cMain)).comp
      (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
        (TauCeti.Oracle.Single.Code.pair .left .right))).eval O k := by
  rw [Denumerable.ofNat_encode, TauCeti.Oracle.Single.Code.eval_comp]
  refine Part.mem_bind_iff.mpr ⟨Nat.pair (Encodable.encode w) k, ?_, ?_⟩
  · simp [TauCeti.Oracle.Single.Code.eval_pair, Seq.seq]
  · rw [h]; exact Part.mem_some y

private lemma unique_of_rat_approx_eval {d : ℕ}
    {evalFn : (ℕ → (Fin d → ℚ)) → ℕ → Part ℕ} {f₁ f₂ : unitCube d → ℝ}
    (h₁ : ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
      ∃ q : ℚ, Encodable.encode q ∈ evalFn φ k ∧ |(q : ℝ) - f₁ x| < (2 : ℝ) ^ (-(k : ℤ)))
    (h₂ : ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
      ∃ q : ℚ, Encodable.encode q ∈ evalFn φ k ∧ |(q : ℝ) - f₂ x| < (2 : ℝ) ^ (-(k : ℤ))) :
    f₁ = f₂ := by
  funext x; obtain ⟨φ, hφ⟩ := exists_isCubeRatOracle d x.1
  refine eq_of_abs_sub_lt_two_zpow fun k ↦ ?_
  obtain ⟨q₁, hmem₁, hlt₁⟩ := h₁ x φ hφ (k + 1)
  obtain ⟨q₂, hmem₂, hlt₂⟩ := h₂ x φ hφ (k + 1)
  have hq : q₁ = q₂ := Encodable.encode_injective (Part.mem_unique hmem₁ hmem₂); subst hq
  have htri : |f₁ x - f₂ x| ≤ |(q₁ : ℝ) - f₁ x| + |(q₁ : ℝ) - f₂ x| := by
    have := abs_sub_le (f₁ x) (q₁ : ℝ) (f₂ x); rwa [abs_sub_comm (f₁ x) (q₁ : ℝ)] at this
  have hdbl : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← two_mul, ← zpow_one_add₀ (by norm_num)]; congr 1; omega
  linarith

/-- Single-oracle program `c` computes `f : unitCube d → ℝ` from rational cube oracles. -/
def ComputesCubeWithCode (d : ℕ) (c : TauCeti.Oracle.Single.Code) (f : unitCube d → ℝ) : Prop :=
  ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
    ∃ q : ℚ, Encodable.encode q ∈ c.eval (encodeCubeOracle d φ) k ∧
      |(q : ℝ) - f x| < (2 : ℝ) ^ (-(k : ℤ))

lemma computesCubeWithCode_def (d : ℕ) (c : TauCeti.Oracle.Single.Code) (f : unitCube d → ℝ) :
    ComputesCubeWithCode d c f =
      (∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
        ∃ q : ℚ, Encodable.encode q ∈ c.eval (encodeCubeOracle d φ) k ∧
          |(q : ℝ) - f x| < (2 : ℝ) ^ (-(k : ℤ))) := rfl

@[simp, grind =]
lemma computesCubeWithCode_iff {d : ℕ} {c : TauCeti.Oracle.Single.Code} {f : unitCube d → ℝ} :
    ComputesCubeWithCode d c f ↔
      ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
        ∃ q : ℚ, Encodable.encode q ∈ c.eval (encodeCubeOracle d φ) k ∧
          |(q : ℝ) - f x| < (2 : ℝ) ^ (-(k : ℤ)) := Iff.rfl

theorem computesCubeWithCode_unique {d : ℕ} {c : TauCeti.Oracle.Single.Code}
    {f₁ f₂ : unitCube d → ℝ}
    (h₁ : ComputesCubeWithCode d c f₁) (h₂ : ComputesCubeWithCode d c f₂) : f₁ = f₂ :=
  unique_of_rat_approx_eval h₁ h₂

/-- A function `f : unitCube d → ℝ` is Type-2 computable if some single-oracle code computes it. -/
def IsType2CubeComputable (d : ℕ) (f : unitCube d → ℝ) : Prop :=
  ∃ c : TauCeti.Oracle.Single.Code, ComputesCubeWithCode d c f

lemma isType2CubeComputable_def (d : ℕ) (f : unitCube d → ℝ) :
    IsType2CubeComputable d f =
      (∃ c : TauCeti.Oracle.Single.Code, ComputesCubeWithCode d c f) := rfl

@[simp, grind =] lemma isType2CubeComputable_iff {d : ℕ} {f : unitCube d → ℝ} :
    IsType2CubeComputable d f ↔ ∃ c : TauCeti.Oracle.Single.Code, ComputesCubeWithCode d c f :=
  Iff.rfl

theorem isType2CubeComputable_const_rat (d : ℕ) (q : ℚ) :
    IsType2CubeComputable d (fun _ ↦ (q : ℝ)) :=
  ⟨constCode (Encodable.encode q), fun _ _ _ _ ↦ ⟨q, by simp, by simp⟩⟩

theorem exists_isType2CubeComputable (d : ℕ) :
    ∃ f : unitCube d → ℝ, IsType2CubeComputable d f :=
  ⟨fun _ ↦ ((0 : ℚ) : ℝ), isType2CubeComputable_const_rat d 0⟩

/-- The discontinuous threshold step function $\mathbf{1}_{x > 1/2}$ on `Computability.unitCube 1`
is not Type-2 computable. -/
theorem not_isType2CubeComputable_step :
    ¬ IsType2CubeComputable 1 (fun x : unitCube 1 ↦ if x.1 0 ≤ 1 / 2 then 0 else 1) := by
  let f : unitCube 1 → ℝ := fun x ↦ if x.1 0 ≤ 1 / 2 then 0 else 1
  rintro ⟨c, hc⟩; change ComputesCubeWithCode 1 c f at hc
  let x₀ : unitCube 1 := ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), fun _ ↦ by norm_num⟩
  let φ₀ : ℕ → (Fin 1 → ℚ) := fun _ _ ↦ 1 / 2
  have hφ₀ : IsCubeRatOracle 1 φ₀ x₀.1 := fun n ↦ by
    have hzero : x₀.1 - toEuclideanRat 1 (φ₀ n) = 0 := by
      ext i; fin_cases i; simp [x₀, φ₀, toEuclideanRat]
    rw [hzero, norm_zero]; positivity
  obtain ⟨q, hqmem, hqlt⟩ := hc x₀ φ₀ hφ₀ 2
  have hdom : (PaperLib.Oracle.Single.Code.evalHalt (encodeCubeOracle 1 φ₀) c 2).Dom :=
    PaperLib.Oracle.Single.Code.dom_evalHalt_iff.mpr
      (Part.dom_iff_mem.mpr ⟨Encodable.encode q, hqmem⟩)
  let dHalt := (PaperLib.Oracle.Single.Code.evalHalt (encodeCubeOracle 1 φ₀) c 2).get hdom
  have hd_mem : dHalt ∈ PaperLib.Oracle.Single.Code.evalHalt (encodeCubeOracle 1 φ₀) c 2 :=
    Part.get_mem hdom
  have hd_out : dHalt.output = Encodable.encode q :=
    Part.mem_unique (PaperLib.Oracle.Single.Code.output_mem_eval hd_mem) hqmem
  let u := dHalt.use; let δ : ℚ := (2 : ℚ) ^ (-((u : ℤ) + 2))
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by dsimp only [δ]; push_cast; positivity
  have hδ_le : (δ : ℝ) ≤ 1 / 4 := by
    dsimp only [δ]; push_cast
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -((u : ℤ) + 2) ≤ -2)).trans_eq
      (by norm_num)
  let x₁ : unitCube 1 := ⟨WithLp.toLp 2 (fun _ ↦ ((1 / 2 + δ : ℚ) : ℝ)), fun _ ↦ by
    simp only [Set.mem_Icc, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    constructor <;> linarith⟩
  let φ₁ : ℕ → (Fin 1 → ℚ) := fun n _ ↦ if n < u then 1 / 2 else 1 / 2 + δ
  have hφ₁ : IsCubeRatOracle 1 φ₁ x₁.1 := fun n ↦ by
    have hnorm : ‖x₁.1 - toEuclideanRat 1 (φ₁ n)‖ = |(x₁.1 0) - (φ₁ n 0 : ℝ)| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm]; dsimp only [x₁, φ₁]; split_ifs with hn
    · simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        add_sub_cancel_left, abs_of_pos hδ_pos]
      dsimp only [δ]; push_cast; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    · simp only [sub_self, abs_zero]; positivity
  have heqOn : Set.EqOn (encodeCubeOracle 1 φ₀ : ℕ →. ℕ) (encodeCubeOracle 1 φ₁ : ℕ →. ℕ)
      (Set.Iio u) := fun k hk ↦ by
    have hfun : φ₁ k = φ₀ k :=
      funext fun _ ↦ ite_eq_left_iff.mpr fun nh ↦ (nh (Set.mem_Iio.mp hk)).elim
    simp [encodeCubeOracle, hfun]
  have heval₁ := (PaperLib.Oracle.Single.Code.eval_eq_and_evalUse_eq_of_eqOn hd_mem heqOn).1
  obtain ⟨q', hq'mem, hq'lt⟩ := hc x₁ φ₁ hφ₁ 2
  rw [heval₁, Part.mem_some_iff, hd_out] at hq'mem
  have hqq' : q' = q := Encodable.encode_injective hq'mem; subst hqq'
  have hfx₀ : f x₀ = 0 := by simp [f, x₀]
  have hfx₁ : f x₁ = 1 := by
    have hgt : ¬ (x₁.1 0 ≤ 1 / 2) := not_le.mpr (by
      change (1 / 2 : ℝ) < ((1 / 2 + δ : ℚ) : ℝ); push_cast; linarith)
    exact ite_eq_right_iff.mpr fun hle ↦ (hgt hle).elim
  rw [hfx₀, sub_zero] at hqlt; rw [hfx₁] at hq'lt
  have h14 : (2 : ℝ) ^ (-((2 : ℕ) : ℤ)) = 1 / 4 := by norm_num
  rw [h14] at hqlt hq'lt
  have htri : (1 : ℝ) ≤ |(q' : ℝ)| + |(q' : ℝ) - 1| := by
    have := abs_sub_le (0 : ℝ) (q' : ℝ) 1; simpa [abs_sub_comm] using this
  linarith

theorem exists_not_isType2CubeComputable :
    ∃ f : unitCube 1 → ℝ, ¬ IsType2CubeComputable 1 f := ⟨_, not_isType2CubeComputable_step⟩

/-- Program `p` computes `f : unitCube d → ℝ` in the parametric Type-2 model on `U`. -/
def Type2ComputesCubeOn (U : List Bool → List Bool →. List Bool)
    (d : ℕ) (p : List Bool) (f : unitCube d → ℝ) : Prop :=
  ∃ (e : ℕ) (w : List Bool),
    pairStrings (natAsString e) w ∈ U p [] ∧
      ComputesCubeWithCode d
        ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
          (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
            (TauCeti.Oracle.Single.Code.pair .left .right))) f

lemma type2ComputesCubeOn_def (U : List Bool → List Bool →. List Bool)
    (d : ℕ) (p : List Bool) (f : unitCube d → ℝ) :
    Type2ComputesCubeOn U d p f =
      (∃ (e : ℕ) (w : List Bool),
        pairStrings (natAsString e) w ∈ U p [] ∧
          ComputesCubeWithCode d
            ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
              (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
                (TauCeti.Oracle.Single.Code.pair .left .right))) f) := rfl

@[simp, grind =]
lemma type2ComputesCubeOn_iff {U : List Bool → List Bool →. List Bool}
    {d : ℕ} {p : List Bool} {f : unitCube d → ℝ} :
    Type2ComputesCubeOn U d p f ↔
      ∃ (e : ℕ) (w : List Bool),
        pairStrings (natAsString e) w ∈ U p [] ∧
          ComputesCubeWithCode d
            ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
              (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
                (TauCeti.Oracle.Single.Code.pair .left .right))) f := Iff.rfl

theorem type2ComputesCubeOn_unique {U : List Bool → List Bool →. List Bool}
    {d : ℕ} {p : List Bool} {f₁ f₂ : unitCube d → ℝ}
    (h₁ : Type2ComputesCubeOn U d p f₁) (h₂ : Type2ComputesCubeOn U d p f₂) : f₁ = f₂ := by
  obtain ⟨e₁, w₁, hm₁, hc₁⟩ := h₁; obtain ⟨e₂, w₂, hm₂, hc₂⟩ := h₂
  have hpair := pairStrings_inj.mp (Part.mem_unique hm₁ hm₂)
  have he : e₁ = e₂ := natAsString_injective hpair.1; have hw : w₁ = w₂ := hpair.2
  subst he; subst hw; exact computesCubeWithCode_unique hc₁ hc₂

/-- Type-2 prefix-free complexity of `f : unitCube d → ℝ` relative to `U`. -/
noncomputable def type2CubeComplexityWRT (U : List Bool → List Bool →. List Bool)
    (d : ℕ) (f : unitCube d → ℝ) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : Type2ComputesCubeOn U d p f), (p.length : ℕ∞)

/-- Type-2 prefix-free complexity of `f : unitCube d → ℝ` on `Computability.univPrefixMachine`. -/
noncomputable def type2CubeComplexity (d : ℕ) (f : unitCube d → ℝ) : ℕ∞ :=
  type2CubeComplexityWRT univPrefixMachine d f

lemma type2CubeComplexityWRT_def (U : List Bool → List Bool →. List Bool)
    (d : ℕ) (f : unitCube d → ℝ) :
    type2CubeComplexityWRT U d f =
      ⨅ (p : List Bool) (_ : Type2ComputesCubeOn U d p f), (p.length : ℕ∞) := rfl

lemma type2CubeComplexity_def (d : ℕ) (f : unitCube d → ℝ) :
    type2CubeComplexity d f = type2CubeComplexityWRT univPrefixMachine d f := rfl

lemma type2CubeComplexityWRT_le_of_type2ComputesCubeOn
    {U : List Bool → List Bool →. List Bool} {d : ℕ} {p : List Bool} {f : unitCube d → ℝ}
    (hp : Type2ComputesCubeOn U d p f) : type2CubeComplexityWRT U d f ≤ p.length :=
  progComplexityOf_le hp

lemma type2CubeComplexity_le_of_type2ComputesCubeOn
    {d : ℕ} {p : List Bool} {f : unitCube d → ℝ}
    (hp : Type2ComputesCubeOn univPrefixMachine d p f) : type2CubeComplexity d f ≤ p.length :=
  progComplexityOf_le hp

lemma type2CubeComplexityWRT_le_iff {U : List Bool → List Bool →. List Bool}
    {d : ℕ} {f : unitCube d → ℝ} {k : ℕ} :
    type2CubeComplexityWRT U d f ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ Type2ComputesCubeOn U d p f := progComplexityOf_le_iff

lemma type2CubeComplexity_le_iff {d : ℕ} {f : unitCube d → ℝ} {k : ℕ} :
    type2CubeComplexity d f ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ Type2ComputesCubeOn univPrefixMachine d p f :=
  progComplexityOf_le_iff

lemma exists_prog_type2CubeComplexity_lt_top {d : ℕ} {f : unitCube d → ℝ}
    (h : type2CubeComplexity d f < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = type2CubeComplexity d f ∧
      Type2ComputesCubeOn univPrefixMachine d p f := exists_prog_of_progComplexityOf_lt_top h

theorem type2CubeComplexityWRT_invariance {U₁ U₂ : List Bool → List Bool →. List Bool}
    (hU₁ : IsUniversalPrefixMachine U₁) (hU₂ : IsUniversalPrefixMachine U₂) :
    ∃ c : ℕ, ∀ (d : ℕ) (f : unitCube d → ℝ),
      type2CubeComplexityWRT U₁ d f ≤ type2CubeComplexityWRT U₂ d f + c := by
  obtain ⟨c, hc⟩ := hU₁.2 U₂ hU₂.1
  refine ⟨c, fun d f ↦ progComplexityOf_le_add_of_sim fun p hp ↦ ?_⟩
  obtain ⟨q, hqlen, hq⟩ := hc p; obtain ⟨e, w, hm, hcomp⟩ := hp
  exact ⟨q, hqlen, e, w, hq [] _ hm, hcomp⟩

theorem type2CubeComplexity_lt_top_iff {d : ℕ} {f : unitCube d → ℝ} :
    type2CubeComplexity d f < ⊤ ↔ IsType2CubeComputable d f := by
  change progComplexityOf (fun p ↦ Type2ComputesCubeOn univPrefixMachine d p f) < ⊤ ↔ _
  rw [progComplexityOf_lt_top_iff]
  refine ⟨fun ⟨p, e, w, _, hc⟩ ↦ ⟨_, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  let c' : TauCeti.Oracle.Single.Code := c.comp .right
  let e : ℕ := Encodable.encode c'
  obtain ⟨p, hp⟩ := exists_univPrefixMachine_eq (pairStrings (natAsString e) []) []
  refine ⟨p, e, [], hp, fun x φ hφ k ↦ ?_⟩
  obtain ⟨q, hqmem, hqlt⟩ := hc x φ hφ k
  refine ⟨q, mem_eval_curried_code ?_, hqlt⟩
  dsimp only [c']
  rw [TauCeti.Oracle.Single.Code.eval_comp, TauCeti.Oracle.Single.Code.eval_right, Nat.unpair_pair]
  change Part.bind (Part.some k) (fun n ↦ (c.eval (encodeCubeOracle d φ) n : Part ℕ)) =
    Part.some (Encodable.encode q)
  exact (Part.bind_some k (fun n ↦ (c.eval (encodeCubeOracle d φ) n : Part ℕ))).trans
    (Part.eq_some_iff.mpr hqmem)

theorem finite_type2CubeComplexity_le (d k : ℕ) :
    {f : unitCube d → ℝ | type2CubeComplexity d f ≤ k}.Finite :=
  (finite_and_natCard_sublevel {f : unitCube d → ℝ | type2CubeComplexity d f ≤ k} k
    (P := fun f p ↦ Type2ComputesCubeOn univPrefixMachine d p f)
    (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [])
    (fun _ hf ↦ progComplexityOf_le_iff.mp hf)
    (fun _ _ ⟨_, _, hm, _⟩ ↦ Set.mem_ofPred_eq.mpr hm.fst)
    (fun _ _ _ h₁ h₂ ↦ type2ComputesCubeOn_unique h₁ h₂)).1

theorem natCard_type2CubeComplexity_le (d k : ℕ) :
    Nat.card {f : unitCube d → ℝ | type2CubeComplexity d f ≤ k} ≤ 2 ^ k :=
  (finite_and_natCard_sublevel {f : unitCube d → ℝ | type2CubeComplexity d f ≤ k} k
    (P := fun f p ↦ Type2ComputesCubeOn univPrefixMachine d p f)
    (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [])
    (fun _ hf ↦ progComplexityOf_le_iff.mp hf)
    (fun _ _ ⟨_, _, hm, _⟩ ↦ Set.mem_ofPred_eq.mpr hm.fst)
    (fun _ _ _ h₁ h₂ ↦ type2ComputesCubeOn_unique h₁ h₂)).2

theorem natCard_type2CubeComplexity_le_two_pow_succ_sub_one (d k : ℕ) :
    Nat.card {f : unitCube d → ℝ | type2CubeComplexity d f ≤ k} ≤ 2 ^ (k + 1) - 1 :=
  (natCard_type2CubeComplexity_le d k).trans (two_pow_le_two_pow_succ_sub_one k)

/-- Parametric oracle-evaluator upper bound for Type-2 cube complexity. -/
theorem exists_const_type2CubeComplexity_le_of_oracle_eval
    {step : List Bool → ℕ → ℕ} {eval : List Bool → List ℚ → ℕ → ℚ}
    (hstep : Computable₂ step)
    (heval : Computable (fun p : List Bool × List ℚ × ℕ ↦ eval p.1 p.2.1 p.2.2)) :
    ∃ c : ℕ, ∀ (d : ℕ) (w : List Bool) (f : unitCube d → ℝ),
      (∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 →
        ∀ k : ℕ, |((eval w (List.ofFn (φ (step w k))) k : ℚ) : ℝ) - f x| <
          (2 : ℝ) ^ (-(k : ℤ))) →
      type2CubeComplexity d f ≤ w.length + 2 * Nat.log 2 w.length + c := by
  let unp₁ := Computable.fst.comp Computable.unpair
  let unp₂ := Computable.snd.comp Computable.unpair
  obtain ⟨cStep, hcStep⟩ := exists_code_of_computable
    (hstep.comp ((computable_decodeD (List Bool)).comp unp₁) unp₂)
  let outNat : ℕ → ℕ := fun n ↦
    encodeRatRaw (eval
      (decodeD (List Bool) n.unpair.1.unpair.1)
      (decodeRatListRaw n.unpair.2)
      n.unpair.1.unpair.2)
  obtain ⟨cOut, hcOut⟩ := exists_code_of_computable
    ((computable_encodeRatRaw.comp (heval.comp
      (((computable_decodeD (List Bool)).comp (unp₁.comp unp₁)).pair
        ((computable_decodeRatListRaw.comp unp₂).pair (unp₂.comp unp₁))))).of_eq
      fun _ ↦ by dsimp only [outNat])
  let cMain : TauCeti.Oracle.Single.Code :=
    cOut.comp (TauCeti.Oracle.Single.Code.pair
      (TauCeti.Oracle.Single.Code.pair .left .right)
      (TauCeti.Oracle.Single.Code.comp .oracle cStep))
  let e : ℕ := Encodable.encode cMain
  obtain ⟨c, hc⟩ := exists_const_prefixComplexity_pairStrings e
  refine ⟨c, fun d w f happrox ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := hc w
  have htype2 : Type2ComputesCubeOn univPrefixMachine d p f := by
    refine ⟨e, w, hp, fun x φ hφ k ↦
      ⟨eval w (List.ofFn (φ (step w k))) k, mem_eval_curried_code ?_, happrox x φ hφ k⟩⟩
    dsimp only [cMain]; rw [TauCeti.Oracle.Single.Code.eval_comp]
    refine Part.bind_eq_some_iff.mpr
      ⟨Nat.pair (Nat.pair (Encodable.encode w) k) (encodeCubeOracle d φ (step w k)), ?_, ?_⟩
    · have horc_step : TauCeti.Oracle.Single.Code.eval (encodeCubeOracle d φ : ℕ →. ℕ)
          (.comp .oracle cStep) (Nat.pair (Encodable.encode w) k) =
          Part.some (encodeCubeOracle d φ (step w k)) := by
        rw [TauCeti.Oracle.Single.Code.eval_comp, hcStep,
          TauCeti.Oracle.Single.Code.eval_oracle, part_some_bind_pfun]
        simp only [Nat.unpair_pair, decodeD_encode]
      simp [TauCeti.Oracle.Single.Code.eval_pair, Seq.seq, horc_step]
    · rw [hcOut]; simp only [Nat.unpair_pair, decodeD_encode, encodeCubeOracle_apply,
        decodeRatListRaw_encode, encodeRatRaw_eq_encode]
  exact (type2CubeComplexity_le_of_type2ComputesCubeOn htype2).trans (Nat.cast_le.mpr hplen)

end UnitCubeAndType2

end Computability

end
