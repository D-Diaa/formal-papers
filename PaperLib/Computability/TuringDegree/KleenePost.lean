module

public import PaperLib.Computability.TuringDegree.Basic
public import Mathlib.Order.Antichain
public import TauCeti.Computability.SingleOracle.Evaln

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Kleene–Post Finite-Extension Forcing Below the Halting Degree

This module formalizes the Kleene–Post (1954) finite-extension forcing construction below the
halting degree `TuringDegree.ofSet (∅ : Set ℕ).jump`, producing a single `Δ⁰₂` oracle set
`TauCeti.KleenePost.limitSet` whose Cantor columns generate computably independent Turing degrees,
embed all finite subsets of `ℕ` and all finite Boolean algebras into `[⊥, ofSet (∅ : Set ℕ).jump)`,
and yield strictly increasing and strictly decreasing infinite chains in
`(⊥, ofSet (∅ : Set ℕ).jump)`.

## Main declarations

- `Set.cantorColumn`, `Set.complColumn`, `Set.tailColumns`: Cantor columns `A^{[i]}`,
  complementary-column sets `B_{-i}(A)`, and tail-column sets `S_k(A)`, with reduction lemmas.
- `TauCeti.KleenePost.maskColumn`, `TauCeti.KleenePost.padPrefix`, `TauCeti.KleenePost.stage`,
  `TauCeti.KleenePost.limitSet`, `TuringDegree.kleenePost`: string column mask `B_{-i}(ρ)`,
  Kleene–Post diagonalization sequence `(σ_r)`, limit set `A_{\mathrm{KP}}`, and degrees `d_i`.
- `TauCeti.KleenePost.limitSet_turingReducible_jump_empty`,
  `TauCeti.KleenePost.not_cantorColumn_limitSet_turingReducible_complColumn`,
  `TuringDegree.bot_lt_kleenePost`, `TuringDegree.kleenePost_lt_ofSet_jump_empty`,
  `TuringDegree.not_kleenePost_le_sup`, `TuringDegree.isAntichain_range_kleenePost`:
  `∅'`-computability, mutual independence, finite-join avoidance, and infinite antichain below `0'`.
- `TuringDegree.kleenePostFinsetEmbedding`, `TuringDegree.kleenePostFinSetEmbedding`,
  `TuringDegree.strictMono_sup_range_succ_kleenePost`,
  `TuringDegree.strictAnti_ofSet_tailColumns_succ_limitSet`, `TuringDegree.not_wellFounded_lt`,
  `TuringDegree.not_wellFounded_lt_isTotal`: Boolean embeddings and infinite chains below `0'`.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single TauCeti.ArithmeticalHierarchy

/-! ### Columns, complementary-column sets, and tail-column sets -/

namespace Set

private theorem sep_turingReducible_of_primrecPred {B C : Set ℕ} {P : ℕ → Prop}
    (hBC : B = {z ∈ C | P z}) (hP : PrimrecPred P) : B.oracle ≤ᵀ C.oracle := by
  have hEq : B = C ∩ {z | P z} := hBC
  exact hEq ▸ inter_turingReducible (TuringReducible.refl C.oracle)
    (((partrec_oracle_iff {z | P z}).mpr hP.computablePred).turingReducible)

/-- The `i`-th Cantor column `A^{[i]} := {x ∈ ℕ | Nat.pair i x ∈ A}` of `A : Set ℕ`. -/
def cantorColumn (A : Set ℕ) (i : ℕ) : Set ℕ := {x : ℕ | Nat.pair i x ∈ A}

/-- Definitional unfolding of `Set.cantorColumn`. -/
theorem cantorColumn_def (A : Set ℕ) (i : ℕ) : A.cantorColumn i = {x | Nat.pair i x ∈ A} := (rfl)

/-- Membership in `A.cantorColumn i` reduces to membership of `Nat.pair i x` in `A`. -/
@[simp, grind =] theorem mem_cantorColumn {A : Set ℕ} {i x : ℕ} :
    x ∈ A.cantorColumn i ↔ Nat.pair i x ∈ A := Iff.rfl

/-- The complementary-column set `B_{-i}(A) := {z ∈ A | z.unpair.1 ≠ i}` omitting column `i`. -/
def complColumn (A : Set ℕ) (i : ℕ) : Set ℕ := {z ∈ A | z.unpair.1 ≠ i}

/-- Definitional unfolding of `Set.complColumn`. -/
theorem complColumn_def (A : Set ℕ) (i : ℕ) : A.complColumn i = {z ∈ A | z.unpair.1 ≠ i} := (rfl)

/-- Membership in `A.complColumn i` holds iff `z ∈ A` and `z.unpair.1 ≠ i`. -/
@[simp, grind =] theorem mem_complColumn {A : Set ℕ} {i z : ℕ} :
    z ∈ A.complColumn i ↔ z ∈ A ∧ z.unpair.1 ≠ i := Iff.rfl

/-- Membership of a Cantor pair `Nat.pair j x` in `A.complColumn i`. -/
@[grind =] theorem pair_mem_complColumn {A : Set ℕ} {i j x : ℕ} :
    Nat.pair j x ∈ A.complColumn i ↔ Nat.pair j x ∈ A ∧ j ≠ i := by simp

/-- The tail-column set `S_k(A) := {z ∈ A | k ≤ z.unpair.1}` retaining columns at or above `k`. -/
def tailColumns (A : Set ℕ) (k : ℕ) : Set ℕ := {z ∈ A | k ≤ z.unpair.1}

/-- Definitional unfolding of `Set.tailColumns`. -/
theorem tailColumns_def (A : Set ℕ) (k : ℕ) : A.tailColumns k = {z ∈ A | k ≤ z.unpair.1} := (rfl)

/-- Membership in `A.tailColumns k` holds iff `z ∈ A` and `k ≤ z.unpair.1`. -/
@[simp, grind =] theorem mem_tailColumns {A : Set ℕ} {k z : ℕ} :
    z ∈ A.tailColumns k ↔ z ∈ A ∧ k ≤ z.unpair.1 := Iff.rfl

/-- Taking all tail columns from index `0` recovers `A`. -/
@[simp, grind =] theorem tailColumns_zero (A : Set ℕ) : A.tailColumns 0 = A := by ext z; simp

/-- Membership of a Cantor pair `Nat.pair j x` in `A.tailColumns k`. -/
@[grind =] theorem pair_mem_tailColumns {A : Set ℕ} {k j x : ℕ} :
    Nat.pair j x ∈ A.tailColumns k ↔ Nat.pair j x ∈ A ∧ k ≤ j := by simp

/-- Every column `A.cantorColumn i` reduces one-one to `A` via `x ↦ Nat.pair i x`. -/
theorem oneOneReducible_cantorColumn (A : Set ℕ) (i : ℕ) :
    OneOneReducible (· ∈ A.cantorColumn i) (· ∈ A) :=
  ⟨Nat.pair i, (Primrec₂.natPair.comp (Primrec.const i) Primrec.id).to_comp,
    fun x y h ↦ by simpa using (Nat.pair_eq_pair.mp h).2, fun _ ↦ Iff.rfl⟩

/-- Every column `A.cantorColumn i` has oracle Turing reducible to `A.oracle`. -/
theorem turingReducible_cantorColumn (A : Set ℕ) (i : ℕ) : (A.cantorColumn i).oracle ≤ᵀ A.oracle :=
  (A.oneOneReducible_cantorColumn i).to_many_one.turingReducible_oracle

/-- For `j ≠ i`, the `j`-th column `A.cantorColumn j` reduces one-one to `A.complColumn i`. -/
theorem oneOneReducible_cantorColumn_complColumn (A : Set ℕ) {i j : ℕ} (hij : j ≠ i) :
    OneOneReducible (· ∈ A.cantorColumn j) (· ∈ A.complColumn i) :=
  ⟨Nat.pair j, (Primrec₂.natPair.comp (Primrec.const j) Primrec.id).to_comp,
    fun x y h ↦ by simpa using (Nat.pair_eq_pair.mp h).2, fun x ↦ by simp [hij]⟩

/-- For `j ≠ i`, `(A.cantorColumn j).oracle` is Turing reducible to `(A.complColumn i).oracle`. -/
theorem turingReducible_cantorColumn_complColumn (A : Set ℕ) {i j : ℕ} (hij : j ≠ i) :
    (A.cantorColumn j).oracle ≤ᵀ (A.complColumn i).oracle :=
  (A.oneOneReducible_cantorColumn_complColumn hij).to_many_one.turingReducible_oracle

/-- The complementary-column set `A.complColumn i` is Turing reducible to `A`. -/
theorem complColumn_turingReducible (A : Set ℕ) (i : ℕ) : (A.complColumn i).oracle ≤ᵀ A.oracle :=
  sep_turingReducible_of_primrecPred rfl
    (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const i)).not

/-- The tail-column set `A.tailColumns k` is Turing reducible to `A`. -/
theorem tailColumns_turingReducible (A : Set ℕ) (k : ℕ) : (A.tailColumns k).oracle ≤ᵀ A.oracle :=
  sep_turingReducible_of_primrecPred rfl
    (Primrec.nat_le.comp (Primrec.const k) (Primrec.fst.comp Primrec.unpair))

/-- Column `A.cantorColumn k` reduces one-one to the tail-column set `A.tailColumns k`. -/
theorem oneOneReducible_cantorColumn_tailColumns (A : Set ℕ) (k : ℕ) :
    OneOneReducible (· ∈ A.cantorColumn k) (· ∈ A.tailColumns k) :=
  ⟨Nat.pair k, (Primrec₂.natPair.comp (Primrec.const k) Primrec.id).to_comp,
    fun x y h ↦ by simpa using (Nat.pair_eq_pair.mp h).2, fun x ↦ by simp⟩

/-- `(A.cantorColumn k).oracle` is Turing reducible to `(A.tailColumns k).oracle`. -/
theorem turingReducible_cantorColumn_tailColumns (A : Set ℕ) (k : ℕ) :
    (A.cantorColumn k).oracle ≤ᵀ (A.tailColumns k).oracle :=
  (A.oneOneReducible_cantorColumn_tailColumns k).to_many_one.turingReducible_oracle

/-- For `k₁ ≤ k₂`, `A.tailColumns k₂` is Turing reducible to `A.tailColumns k₁`. -/
theorem tailColumns_turingReducible_tailColumns (A : Set ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (A.tailColumns k₂).oracle ≤ᵀ (A.tailColumns k₁).oracle :=
  sep_turingReducible_of_primrecPred (by
    ext z; simp only [mem_tailColumns, mem_ofPred_eq]
    exact ⟨fun ⟨hz, hk₂⟩ ↦ ⟨⟨hz, hk.trans hk₂⟩, hk₂⟩, fun ⟨⟨hz, _⟩, hk₂⟩ ↦ ⟨hz, hk₂⟩⟩)
    (Primrec.nat_le.comp (Primrec.const k₂) (Primrec.fst.comp Primrec.unpair))

/-- Whenever `i < k`, `A.tailColumns k` is Turing reducible to `A.complColumn i`. -/
theorem tailColumns_turingReducible_complColumn (A : Set ℕ) {i k : ℕ} (hik : i < k) :
    (A.tailColumns k).oracle ≤ᵀ (A.complColumn i).oracle :=
  sep_turingReducible_of_primrecPred (by
    ext z; simp only [mem_tailColumns, mem_complColumn, mem_ofPred_eq]
    exact ⟨fun ⟨hz, hkz⟩ ↦ ⟨⟨hz, (hik.trans_le hkz).ne'⟩, hkz⟩, fun ⟨⟨hz, _⟩, hkz⟩ ↦ ⟨hz, hkz⟩⟩)
    (Primrec.nat_le.comp (Primrec.const k) (Primrec.fst.comp Primrec.unpair))

end Set

/-! ### Computable enumeration of `{0, 1}^*`, column masking, and Kleene–Post forcing -/

namespace TauCeti.KleenePost

private theorem primrec₂_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (List.replicate : ℕ → α → List α) :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst).to₂).to₂.of_eq fun n a ↦ by
    induction n with | zero => rfl | succ n ih => simp [List.range_succ, List.replicate_succ', ih]

private theorem isPrefix_getElem? {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂) {z : ℕ}
    (hz : z < l₁.length) : l₂[z]? = l₁[z]? := by
  obtain ⟨t, rfl⟩ := h; exact List.getElem?_append_left hz

private theorem getElem?_eq_some_decide_of_iff {l : List Bool} {z : ℕ} {P : Prop}
    [Decidable P] (hz : z < l.length) (hiff : l[z]? = some true ↔ P) :
    l[z]? = some (decide P) := by
  obtain ⟨b, hb⟩ : ∃ b, l[z]? = some b := ⟨l[z]'hz, List.getElem?_eq_getElem hz⟩
  rw [hb, Option.some.injEq] at hiff ⊢
  cases b
  · exact (decide_eq_false (mt hiff.mpr (by decide))).symm
  · exact (decide_eq_true (hiff.mp rfl)).symm

/-- Complementary-column mask `B_{-i}(ρ)` on a finite binary string `ρ : List Bool`, zeroing out
all coordinates `z < ρ.length` in column `i` (`z.unpair.1 = i`) and preserving `ρ` elsewhere. -/
def maskColumn (i : ℕ) (ρ : List Bool) : List Bool :=
  (List.range ρ.length).map fun z ↦ if z.unpair.1 = i then false else ρ[z]?.getD false

/-- Definitional unfolding of `TauCeti.KleenePost.maskColumn`. -/
theorem maskColumn_def (i : ℕ) (ρ : List Bool) :
    maskColumn i ρ =
      (List.range ρ.length).map fun z ↦ if z.unpair.1 = i then false else ρ[z]?.getD false := (rfl)

/-- Masking column `i` preserves the length of the binary string `ρ`. -/
@[simp, grind =] theorem length_maskColumn (i : ℕ) (ρ : List Bool) :
    (maskColumn i ρ).length = ρ.length := by simp [maskColumn]

/-- Masking any column of the empty binary string returns `[]`. -/
@[simp, grind =] theorem maskColumn_nil (i : ℕ) : maskColumn i [] = [] := by simp [maskColumn]

/-- Optional coordinate lookup in `maskColumn i ρ` zeroes out column `i` and preserves others. -/
@[simp, grind =] theorem getElem?_maskColumn (i : ℕ) (ρ : List Bool) (z : ℕ) :
    (maskColumn i ρ)[z]? = ρ[z]?.map fun b ↦ if z.unpair.1 = i then false else b := by
  rw [maskColumn, List.getElem?_map]
  by_cases hz : z < ρ.length
  · simp [hz]
  · rw [List.getElem?_eq_none (by simpa using hz), List.getElem?_eq_none (Nat.not_lt.mp hz)]; rfl

/-- Coordinate lookup in `maskColumn i ρ` at a valid index `z < (maskColumn i ρ).length`. -/
theorem getElem_maskColumn (i : ℕ) (ρ : List Bool) (z : ℕ) (hz : z < (maskColumn i ρ).length) :
    (maskColumn i ρ)[z] = if z.unpair.1 = i then false else ρ[z]'(by simpa using hz) := by
  have hsome := getElem?_maskColumn i ρ z
  rw [List.getElem?_eq_getElem hz, List.getElem?_eq_getElem (by simpa using hz), Option.map_some,
    Option.some.injEq] at hsome
  exact hsome

/-- The binary string mask `maskColumn` is primitive recursive in both arguments. -/
theorem primrec₂_maskColumn : Primrec₂ maskColumn := by
  have hcond : PrimrecRel fun (p : ℕ × List Bool) (z : ℕ) ↦ z.unpair.1 = p.1 :=
    Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)
  have hget : Primrec₂ fun (p : ℕ × List Bool) (z : ℕ) ↦ p.2[z]?.getD false :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const false)
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.ite hcond (Primrec.const false) hget)

/-- **Bit-independence at the diagonal witness index**: when `ρ₀.length = Nat.pair i x`, the bit
`b` at coordinate `Nat.pair i x` lies in column `i` and is masked to `false` by `maskColumn i`. -/
theorem maskColumn_append_singleton_append {i x : ℕ} {ρ₀ τ : List Bool}
    (hρ₀ : ρ₀.length = Nat.pair i x) (b : Bool) :
    maskColumn i (ρ₀ ++ [b] ++ τ) = maskColumn i (ρ₀ ++ [false] ++ τ) := by
  apply List.ext_getElem?; intro z; rw [getElem?_maskColumn, getElem?_maskColumn]
  rcases lt_trichotomy z ρ₀.length with hlt | rfl | hgt
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt]
  · rw [List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl,
      List.getElem?_append_left (by simp), List.getElem?_append_right le_rfl]
    simp [show ρ₀.length.unpair.1 = i by simp [hρ₀]]
  · rw [List.getElem?_append_right (by simpa using hgt),
      List.getElem?_append_right (by simpa using hgt)]
    simp

/-- **Prefix compatibility with `Set.complColumn`**: if `A : Set ℕ` extends `ρ : List Bool`, then
`maskColumn i ρ` agrees with membership in `A.complColumn i` on every index `z < ρ.length`. -/
theorem getElem?_maskColumn_eq_some_true_iff {A : Set ℕ} {ρ : List Bool}
    (hA : ∀ z < ρ.length, ρ[z]? = some true ↔ z ∈ A) (i : ℕ) {z : ℕ} (hz : z < ρ.length) :
    (maskColumn i ρ)[z]? = some true ↔ z ∈ A.complColumn i := by
  rw [getElem?_maskColumn, List.getElem?_eq_getElem hz, Option.map_some, Option.some.injEq,
    Set.mem_complColumn, ← hA z hz, List.getElem?_eq_getElem hz, Option.some.injEq]
  by_cases hi : z.unpair.1 = i <;> simp [hi]

/-- Every numeric oracle answer read from `(maskColumn i ρ).map Bool.toNat` is a valid answer of
`(A.complColumn i).oracle` whenever `A` extends `ρ`. -/
theorem mem_oracle_complColumn_of_maskColumn {A : Set ℕ} {ρ : List Bool}
    (hA : ∀ z < ρ.length, ρ[z]? = some true ↔ z ∈ A) {i z y : ℕ}
    (hy : ((maskColumn i ρ).map Bool.toNat)[z]? = some y) :
    y ∈ (A.complColumn i).oracle z := by
  classical
  rw [List.getElem?_map] at hy
  have hz : z < ρ.length := by
    by_contra hge
    rw [getElem?_maskColumn, List.getElem?_eq_none (Nat.not_lt.mp hge)] at hy; simp at hy
  rw [getElem?_eq_some_decide_of_iff (by simpa using hz)
    (getElem?_maskColumn_eq_some_true_iff hA i hz), Option.map_some, Option.some.injEq] at hy
  subst hy; rw [Set.oracle_apply, Part.mem_some_iff]
  by_cases hmem : z ∈ A.complColumn i <;> simp [hmem]

/-- Zero-padded prefix `σ ++ List.replicate (Nat.pair r.unpair.1 σ.length - σ.length) false` of
length `Nat.pair r.unpair.1 σ.length` at stage `r`. -/
def padPrefix (r : ℕ) (σ : List Bool) : List Bool :=
  σ ++ List.replicate (Nat.pair r.unpair.1 σ.length - σ.length) false

/-- Definitional unfolding of `TauCeti.KleenePost.padPrefix`. -/
theorem padPrefix_def (r : ℕ) (σ : List Bool) :
    padPrefix r σ = σ ++ List.replicate (Nat.pair r.unpair.1 σ.length - σ.length) false := (rfl)

/-- The padded prefix `padPrefix r σ` has length `Nat.pair r.unpair.1 σ.length`. -/
@[simp, grind =] theorem length_padPrefix (r : ℕ) (σ : List Bool) :
    (padPrefix r σ).length = Nat.pair r.unpair.1 σ.length := by
  have := Nat.right_le_pair r.unpair.1 σ.length; simp [padPrefix]; omega

/-- The Kleene–Post finite-extension diagonalization sequence `(σ_r)_{r ∈ ℕ}`: starts at `[]` and
at stage `r = ⟨i, e⟩` pads `σ_r` to `w_r = ⟨i, |σ_r|⟩` and diagonalizes `Φ_e^{B_{-i}(A)}(|σ_r|)`
using the least halting extension pair when one exists, or appends `false` otherwise. -/
noncomputable def stage : ℕ → List Bool
  | 0 => []
  | r + 1 =>
    let σ := stage r; let x := σ.length; let σ_hat := padPrefix r σ
    @dite _
      (∃ p : ℕ, (Code.evaln (fun z ↦ ((maskColumn r.unpair.1
        (σ_hat ++ [false] ++ List.ofNatBool p.unpair.1)).map Bool.toNat)[z]?)
        p.unpair.2 (ofNat Code r.unpair.2) x).isSome = true)
      (Classical.propDecidable _)
      (fun h ↦
        let p₀ := Nat.find h
        let v := ((Code.evaln (fun z ↦ ((maskColumn r.unpair.1
          (σ_hat ++ [false] ++ List.ofNatBool p₀.unpair.1)).map Bool.toNat)[z]?)
          p₀.unpair.2 (ofNat Code r.unpair.2) x).map Code.Halt.output).getD 0
        σ_hat ++ [decide (v = 0)] ++ List.ofNatBool p₀.unpair.1)
      (fun _ ↦ σ_hat ++ [false])

/-- Stage `0` of the Kleene–Post construction is the empty binary string `[]`. -/
@[simp, grind =] theorem stage_zero : stage 0 = [] := by rw [stage]

/-- Halting-case step of `TauCeti.KleenePost.stage` when an extension/fuel witness `p` exists. -/
theorem stage_succ_of_exists {r : ℕ}
    (h : ∃ p : ℕ, (Code.evaln (fun z ↦ ((maskColumn r.unpair.1
      (padPrefix r (stage r) ++ [false] ++ List.ofNatBool p.unpair.1)).map Bool.toNat)[z]?)
      p.unpair.2 (ofNat Code r.unpair.2) (stage r).length).isSome = true) :
    stage (r + 1) =
      let p₀ := Nat.find h
      let v := ((Code.evaln (fun z ↦ ((maskColumn r.unpair.1
        (padPrefix r (stage r) ++ [false] ++ List.ofNatBool p₀.unpair.1)).map Bool.toNat)[z]?)
        p₀.unpair.2 (ofNat Code r.unpair.2) (stage r).length).map Code.Halt.output).getD 0
      padPrefix r (stage r) ++ [decide (v = 0)] ++ List.ofNatBool p₀.unpair.1 := by
  rw [stage]; exact dite_eq_left_of_eq_true (eq_true h)

/-- Non-halting fallback step of `TauCeti.KleenePost.stage` when no witness `p` exists. -/
theorem stage_succ_of_not_exists {r : ℕ}
    (h : ¬ ∃ p : ℕ, (Code.evaln (fun z ↦ ((maskColumn r.unpair.1
      (padPrefix r (stage r) ++ [false] ++ List.ofNatBool p.unpair.1)).map Bool.toNat)[z]?)
      p.unpair.2 (ofNat Code r.unpair.2) (stage r).length).isSome = true) :
    stage (r + 1) = padPrefix r (stage r) ++ [false] := by
  rw [stage]; exact dite_eq_right_of_eq_false (eq_false h)

private def evalProbe (q : (ℕ × List Bool) × ℕ) : Option Code.Halt :=
  Code.evaln (fun z ↦ ((maskColumn q.1.1.unpair.1
    (padPrefix q.1.1 q.1.2 ++ [false] ++ List.ofNatBool q.2.unpair.1)).map Bool.toNat)[z]?)
    q.2.unpair.2 (ofNat Code q.1.1.unpair.2) q.1.2.length

private theorem padPrefix_stage_prefix_stage_succ (r : ℕ) :
    padPrefix r (stage r) <+: stage (r + 1) := by
  by_cases h : ∃ p : ℕ, (evalProbe ((r, stage r), p)).isSome = true
  · rw [stage_succ_of_exists h]; dsimp only; rw [List.append_assoc]; exact List.prefix_append _ _
  · rw [stage_succ_of_not_exists h]; exact List.prefix_append _ _

/-- Each stage prefix `stage r` is a prefix of `stage (r + 1)`. -/
theorem stage_prefix_succ (r : ℕ) : stage r <+: stage (r + 1) :=
  (List.prefix_append _ _).trans (padPrefix_stage_prefix_stage_succ r)

/-- Monotonicity of `stage` under the list-prefix order `<+:`. -/
theorem stage_prefix_of_le {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : stage r₁ <+: stage r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction d with | zero => exact List.prefix_rfl | succ d ih =>
    exact ih.trans (stage_prefix_succ (r₁ + d))

/-- At stage `r`, `Nat.pair r.unpair.1 (stage r).length < (stage (r + 1)).length`. -/
theorem pair_lt_length_stage_succ (r : ℕ) :
    Nat.pair r.unpair.1 (stage r).length < (stage (r + 1)).length := by
  by_cases h : ∃ p : ℕ, (evalProbe ((r, stage r), p)).isSome = true
  · rw [stage_succ_of_exists h]; dsimp only; simp
  · rw [stage_succ_of_not_exists h]; simp

/-- The lengths of `(stage r)` are strictly increasing with `r`. -/
theorem length_stage_lt_length_stage_succ (r : ℕ) :
    (stage r).length < (stage (r + 1)).length :=
  (Nat.right_le_pair r.unpair.1 (stage r).length).trans_lt (pair_lt_length_stage_succ r)

/-- At stage `r`, `(stage r).length` is at least `r`. -/
theorem le_length_stage (r : ℕ) : r ≤ (stage r).length := by
  induction r with | zero => simp | succ r ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (length_stage_lt_length_stage_succ r))

/-- The **Kleene–Post limit set** `A_{\mathrm{KP}} := {z ∈ ℕ | (stage (z + 1))[z]? = some true}`. -/
def limitSet : Set ℕ := {z : ℕ | (stage (z + 1))[z]? = some true}

/-- Definitional unfolding of `TauCeti.KleenePost.limitSet`. -/
theorem limitSet_def : limitSet = {z : ℕ | (stage (z + 1))[z]? = some true} := (rfl)

/-- Membership of `z` in `limitSet` is decided by `(stage (z + 1))[z]? = some true`. -/
@[simp, grind =] theorem mem_limitSet {z : ℕ} :
    z ∈ limitSet ↔ (stage (z + 1))[z]? = some true := Iff.rfl

/-- Every prefix `stage r` agrees with membership in `limitSet` on indices `< (stage r).length`. -/
theorem getElem?_stage_eq_some_true_iff {r z : ℕ} (hz : z < (stage r).length) :
    (stage r)[z]? = some true ↔ z ∈ limitSet := by
  have hz1 : z < (stage (z + 1)).length := Nat.lt_of_succ_le (le_length_stage (z + 1))
  rcases le_total r (z + 1) with hle | hge
  · rw [(isPrefix_getElem? (stage_prefix_of_le hle) hz).symm, mem_limitSet]
  · rw [isPrefix_getElem? (stage_prefix_of_le hge) hz1, mem_limitSet]

/-! ### `∅'`-computability and mutual column independence -/

private theorem primrec_padPrefix : Primrec fun a : ℕ × List Bool ↦ padPrefix a.1 a.2 := by
  have hi := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := List Bool)))
  have hx := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List Bool))
  exact Primrec.list_append.comp Primrec.snd
    (primrec₂_list_replicate.comp (Primrec.nat_sub.comp (Primrec₂.natPair.comp hi hx) hx)
      (Primrec.const false))

private theorem primrec_evalProbe : Primrec evalProbe := by
  have ha : Primrec fun q : (ℕ × List Bool) × ℕ ↦ q.1 := Primrec.fst
  have hp : Primrec fun q : (ℕ × List Bool) × ℕ ↦ q.2 := Primrec.snd
  have hr := Primrec.unpair.comp (Primrec.fst.comp ha)
  have hρ := Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_padPrefix.comp ha) (Primrec.const [false]))
    (Primrec.list_ofNatBool.comp (Primrec.fst.comp (Primrec.unpair.comp hp)))
  have hlist := Primrec.list_map (primrec₂_maskColumn.comp (Primrec.fst.comp hr) hρ)
    ((Primrec.encode.of_eq (g := Bool.toNat) fun b ↦ by cases b <;> rfl).comp Primrec.snd).to₂
  exact Code.primrec_evaln_list.comp (hlist.pair
    ((Primrec.snd.comp (Primrec.unpair.comp hp)).pair
      (((Primrec.ofNat Code).comp (Primrec.snd.comp hr)).pair
        (Primrec.list_length.comp (Primrec.snd.comp ha)))))

private def buildHaltingStage (a : ℕ × List Bool) (p₀ : ℕ) : List Bool :=
  padPrefix a.1 a.2 ++ [decide (((evalProbe (a, p₀)).map Code.Halt.output).getD 0 = 0)] ++
    List.ofNatBool p₀.unpair.1

private theorem primrec₂_buildHaltingStage : Primrec₂ buildHaltingStage := by
  have hout : Primrec fun q : (ℕ × List Bool) × ℕ ↦ ((evalProbe q).map Code.Halt.output).getD 0 :=
    Primrec.option_getD.comp (Primrec.option_map primrec_evalProbe
      (Code.Halt.primrec_output.comp
        (Primrec.snd (α := (ℕ × List Bool) × ℕ) (β := Code.Halt))).to₂) (Primrec.const 0)
  have hb := Primrec.list_cons.comp (Primrec.beq.comp hout (Primrec.const 0))
    (Primrec.const ([] : List Bool))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_padPrefix.comp Primrec.fst) hb)
    (Primrec.list_ofNatBool.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))

/-- The Kleene–Post prefix sequence `stage` is computable relative to `(∅ : Set ℕ).jump.oracle`. -/
theorem computableIn_stage : ComputableIn {(∅ : Set ℕ).jump.oracle} stage := by
  classical
  have hprobe_some : Primrec fun q : (ℕ × List Bool) × ℕ ↦ (evalProbe q).isSome :=
    Primrec.option_isSome.comp primrec_evalProbe
  obtain ⟨g, hg, _, hg_iff⟩ := (isSigma_one_iff.mpr
    ⟨fun q : (ℕ × List Bool) × ℕ ↦ (evalProbe q).isSome, hprobe_some.computableIn,
      fun _ ↦ Iff.rfl⟩ : IsSigma (∅ : Set ℕ) 1 _).oneOneReducible_jump
  let haltsBool : ℕ × List Bool → Bool := fun a ↦ decide ((∅ : Set ℕ).jump.indicator 1 (g a) = 1)
  have hhaltsBool : ComputableIn {(∅ : Set ℕ).jump.oracle} haltsBool :=
    ComputableIn.comp (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn
      (ComputableIn.comp (∅ : Set ℕ).jump.computableIn_indicator hg.computableIn)
  have hhalts_iff : ∀ a : ℕ × List Bool,
      haltsBool a = true ↔ ∃ p : ℕ, (evalProbe (a, p)).isSome = true := fun a ↦
    ⟨fun hb ↦ (hg_iff a).mpr (by by_contra hn; have hn' : g a ∉ (∅ : Set ℕ).jump := hn
                                 simp [haltsBool, hn'] at hb),
     fun hex ↦ by have hm : g a ∈ (∅ : Set ℕ).jump := (hg_iff a).mp hex; simp [haltsBool, hm]⟩
  let searchBool : (ℕ × List Bool) × ℕ → Bool := fun q ↦ (!haltsBool q.1) || (evalProbe q).isSome
  have hnotSearch : ComputableIn {(∅ : Set ℕ).jump.oracle} fun q ↦ !searchBool q :=
    ComputableIn.comp Primrec.not.computableIn <| ComputableIn.comp Primrec.or.computableIn
      ((ComputableIn.comp Primrec.not.computableIn
        (ComputableIn.comp hhaltsBool Primrec.fst.computableIn)).pair hprobe_some.computableIn)
  have hrfind : RecursiveIn {(∅ : Set ℕ).jump.oracle}
      fun a : ℕ × List Bool ↦ Nat.rfind fun p ↦ Part.some (searchBool (a, p)) := by
    refine Nat.RecursiveIn.of_eq (Nat.RecursiveIn.rfind hnotSearch) fun n ↦ ?_
    cases e : decode (α := ℕ × List Bool) n with
    | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
    | some a =>
      simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
        Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some]
      congr 1; funext p; cases searchBool (a, p) <;> rfl
  have hexSearch : ∀ a : ℕ × List Bool, ∃ p : ℕ, searchBool (a, p) = true := fun a ↦ by
    cases h : haltsBool a
    · exact ⟨0, by simp [searchBool, h]⟩
    · obtain ⟨p, hp⟩ := (hhalts_iff a).mp h; exact ⟨p, by simp [searchBool, h, hp]⟩
  let findWitness : ℕ × List Bool → ℕ := fun a ↦ Nat.find (hexSearch a)
  have hfindWitness : ComputableIn {(∅ : Set ℕ).jump.oracle} findWitness :=
    hrfind.of_eq_tot fun a ↦ Nat.mem_rfind.mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec (hexSearch a)).symm, fun {m} hm ↦ Part.mem_some_iff.mpr
        (Bool.eq_false_iff.mpr (Nat.find_min (hexSearch a) hm)).symm⟩
  let stepFn : ℕ × List Bool → List Bool := fun a ↦
    bif haltsBool a then buildHaltingStage a (findWitness a) else padPrefix a.1 a.2 ++ [false]
  have hstepFn : ComputableIn {(∅ : Set ℕ).jump.oracle} stepFn :=
    ComputableIn.comp (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).computableIn
      (hhaltsBool.pair ((ComputableIn.comp primrec₂_buildHaltingStage.computableIn
        (ComputableIn.id.pair hfindWitness)).pair
        (Primrec.list_append.comp primrec_padPrefix (Primrec.const [false])).computableIn))
  have hstep_eq : ∀ r : ℕ, stage (r + 1) = stepFn (r, stage r) := fun r ↦ by
    dsimp only [stepFn, buildHaltingStage]
    by_cases h : ∃ p : ℕ, (evalProbe ((r, stage r), p)).isSome = true
    · have hb_true : haltsBool (r, stage r) = true := (hhalts_iff (r, stage r)).mpr h
      have hfw : findWitness (r, stage r) = Nat.find h :=
        (Nat.find_eq_iff (hexSearch (r, stage r))).mpr
          ⟨by simp [searchBool, hb_true, Nat.find_spec h],
            fun m hm ↦ by simpa [searchBool, hb_true] using Nat.find_min h hm⟩
      rw [stage_succ_of_exists h, hb_true, Bool.cond_true, hfw]; rfl
    · rw [stage_succ_of_not_exists h, Bool.eq_false_iff.mpr (mt (hhalts_iff _).mp h),
        Bool.cond_false]
  have hrec : ComputableIn {(∅ : Set ℕ).jump.oracle} fun r : ℕ ↦
      Nat.rec (motive := fun _ ↦ List Bool) [] (fun n σ ↦ stepFn (n, σ)) r :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const [])
      (ComputableIn.comp hstepFn Primrec.snd.computableIn)
  refine hrec.of_eq fun r ↦ congrArg Part.some ?_
  induction r with | zero => simp | succ r ih => simp [hstep_eq r, ih]

/-- **Kleene–Post `∅'`-computability**: `limitSet` is Turing reducible to `(∅ : Set ℕ).jump`. -/
theorem limitSet_turingReducible_jump_empty : limitSet.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hget : ComputableIn {(∅ : Set ℕ).jump.oracle} fun z : ℕ ↦ (stage (z + 1))[z]? :=
    ComputableIn.comp Primrec.list_getElem?.computableIn
      ((ComputableIn.comp computableIn_stage Primrec.succ.computableIn).pair ComputableIn.id)
  refine (ComputableIn.comp (Primrec.cond (Primrec.beq.comp Primrec.id (Primrec.const (some true)))
    (Primrec.const 1) (Primrec.const 0)).computableIn hget).of_eq fun z ↦ ?_
  by_cases hz : z ∈ limitSet
  · simp [hz, mem_limitSet.mp hz]
  · simp [hz, mt mem_limitSet.mpr hz]

/-- Every column `limitSet.cantorColumn i` is Turing reducible to `(∅ : Set ℕ).jump`. -/
theorem cantorColumn_limitSet_turingReducible_jump_empty (i : ℕ) :
    (limitSet.cantorColumn i).oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
  (limitSet.turingReducible_cantorColumn i).trans limitSet_turingReducible_jump_empty

/-- Every complementary-column set `limitSet.complColumn i` is Turing reducible to `0'`. -/
theorem complColumn_limitSet_turingReducible_jump_empty (i : ℕ) :
    (limitSet.complColumn i).oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
  (limitSet.complColumn_turingReducible i).trans limitSet_turingReducible_jump_empty

/-- **Kleene–Post mutual column independence**: for every `i : ℕ`, the `i`-th column
`limitSet.cantorColumn i` is not Turing reducible to `limitSet.complColumn i`. -/
theorem not_cantorColumn_limitSet_turingReducible_complColumn (i : ℕ) :
    ¬ (limitSet.cantorColumn i).oracle ≤ᵀ (limitSet.complColumn i).oracle := by
  classical
  intro hred
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hred
  let r : ℕ := Nat.pair i (encode c)
  have hri : r.unpair.1 = i := by simp [r]
  have hre : ofNat Code r.unpair.2 = c := by simp [r]
  let x := (stage r).length; let w := Nat.pair i x; let σ_hat := padPrefix r (stage r)
  have hσ_hat_len : σ_hat.length = w := by simp [σ_hat, w, x, ← hri]
  have hB_eq : (limitSet.complColumn i).oracle =
      (((limitSet.complColumn i).indicator 1 : ℕ → ℕ) : ℕ →. ℕ) :=
    funext (limitSet.complColumn i).oracle_apply
  have hy_eval : (limitSet.cantorColumn i).indicator 1 x ∈
      Code.eval (((limitSet.complColumn i).indicator 1 : ℕ → ℕ) : ℕ →. ℕ) c x := by
    rw [← hB_eq, hc, Set.oracle_apply]; exact Part.mem_some _
  obtain ⟨k, d, hd_k, _⟩ := Code.mem_eval_iff_exists_evaln_range_map.mp hy_eval
  let L : ℕ := max k (w + 1)
  have hkL : k ≤ L := le_max_left k (w + 1)
  have hwL : w + 1 ≤ L := le_max_right k (w + 1)
  have hd_L : Code.evaln
      (fun z ↦ ((List.range L).map ((limitSet.complColumn i).indicator 1))[z]?) L c x = some d :=
    Code.evaln_eq_some_of_eqOn (Code.evaln_mono hkL hd_k) fun z hz ↦ by
      have hzk : z < k := (Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd_k)
      simp [hzk, hzk.trans_le hkL]
  let ρL : List Bool := (List.range L).map fun z ↦ decide (z ∈ limitSet)
  have hρL_len : ρL.length = L := by simp [ρL]
  have hσ_hat_ext : ∀ z < w, σ_hat[z]? = some (decide (z ∈ limitSet)) := fun z hz ↦ by
    have hpref := padPrefix_stage_prefix_stage_succ r
    have hz_pad : z < σ_hat.length := hσ_hat_len ▸ hz
    rw [← isPrefix_getElem? hpref hz_pad]
    exact getElem?_eq_some_decide_of_iff (hz_pad.trans_le hpref.length_le)
      (getElem?_stage_eq_some_true_iff (hz_pad.trans_le hpref.length_le))
  have htake : ρL.take w = σ_hat := by
    apply List.ext_getElem?; intro z
    by_cases hz : z < w
    · rw [List.getElem?_take_of_lt hz, hσ_hat_ext z hz]; simp [ρL, show z < L by omega]
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (hσ_hat_len ▸ Nat.not_lt.mp hz)]
  let τ : List Bool := ρL.drop (w + 1)
  have hρL_decomp : ρL = σ_hat ++ [decide (w ∈ limitSet)] ++ τ := by
    rw [← List.take_append_drop (w + 1) ρL, List.take_succ_eq_append_getElem (hρL_len ▸ hwL), htake]
    simp [ρL, τ]
  have hmask_ρL :
      (maskColumn i (σ_hat ++ [false] ++ List.ofNatBool (encode τ))).map
        Bool.toNat = (List.range L).map ((limitSet.complColumn i).indicator 1) := by
    rw [List.ofNatBool_encode,
      ← maskColumn_append_singleton_append hσ_hat_len (decide (w ∈ limitSet)), ← hρL_decomp]
    apply List.ext_getElem?; intro z
    by_cases hz : z < L
    · have hρL_ext : ∀ u < ρL.length, ρL[u]? = some true ↔ u ∈ limitSet := fun u hu ↦ by
        rw [hρL_len] at hu; simp [ρL, hu]
      rw [List.getElem?_map, getElem?_eq_some_decide_of_iff (by simp [hρL_len, hz])
        (getElem?_maskColumn_eq_some_true_iff hρL_ext i (hρL_len ▸ hz)), Option.map_some,
        List.getElem?_map, List.getElem?_range hz, Option.map_some, Option.some.injEq]
      by_cases hmem : z ∈ limitSet.complColumn i <;> simp [hmem]
    · rw [List.getElem?_eq_none (by simp [hρL_len, Nat.not_lt.mp hz]),
        List.getElem?_eq_none (by simp [Nat.not_lt.mp hz])]
  have hex : ∃ p : ℕ, (evalProbe ((r, stage r), p)).isSome = true := by
    refine ⟨Nat.pair (encode τ) L, ?_⟩
    dsimp only [evalProbe]; simp only [r, Nat.unpair_pair, ofNat_encode]
    change (Code.evaln (fun z ↦ ((maskColumn i
      (σ_hat ++ [false] ++ List.ofNatBool (encode τ))).map Bool.toNat)[z]?)
      L c x).isSome = true
    simp_rw [hmask_ρL]; rw [hd_L]; rfl
  let p₀ : ℕ := Nat.find hex
  obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  have hd₀_p : evalProbe ((r, stage r), p₀) = some d₀ := hd₀
  let v : ℕ := d₀.output; let b : Bool := decide (v = 0)
  have hstage_succ_eq : stage (r + 1) = σ_hat ++ [b] ++ List.ofNatBool p₀.unpair.1 := by
    have hs := stage_succ_of_exists hex
    change stage (r + 1) = σ_hat ++
      [decide (((evalProbe ((r, stage r), p₀)).map Code.Halt.output).getD 0 = 0)] ++
      List.ofNatBool p₀.unpair.1 at hs
    simpa only [hd₀_p, Option.map_some, Option.getD_some, v, b] using hs
  have hw_lt_succ : w < (stage (r + 1)).length := by rw [hstage_succ_eq]; simp [hσ_hat_len]
  have hw_iff : w ∈ limitSet ↔ b = true := by
    rw [← getElem?_stage_eq_some_true_iff hw_lt_succ, hstage_succ_eq,
      List.getElem?_append_left (by simp [hσ_hat_len]), List.getElem?_append_right hσ_hat_len.le]
    simp [hσ_hat_len]
  have hmask_eq : maskColumn i (σ_hat ++ [false] ++ List.ofNatBool p₀.unpair.1) =
      maskColumn i (stage (r + 1)) := by
    rw [hstage_succ_eq, maskColumn_append_singleton_append hσ_hat_len b]
  have hd₀' : Code.evaln (fun z ↦ ((maskColumn i (stage (r + 1))).map Bool.toNat)[z]?)
      p₀.unpair.2 c x = some d₀ := by
    dsimp only [evalProbe] at hd₀_p; rw [hri, hre] at hd₀_p
    change Code.evaln (fun z ↦ ((maskColumn i
      (σ_hat ++ [false] ++ List.ofNatBool p₀.unpair.1)).map Bool.toNat)[z]?)
      p₀.unpair.2 c x = some d₀ at hd₀_p
    simp_rw [hmask_eq] at hd₀_p; exact hd₀_p
  have hsound : v ∈ Code.eval (limitSet.complColumn i).oracle c x :=
    Code.evaln_sound hd₀' fun z _ y hy ↦
      mem_oracle_complColumn_of_maskColumn (fun u hu ↦ getElem?_stage_eq_some_true_iff hu) hy
  rw [hc, Set.oracle_apply, Part.mem_some_iff] at hsound
  have hx_col : x ∈ limitSet.cantorColumn i ↔ v = 0 := by
    simpa [Set.mem_cantorColumn, w, b] using hw_iff
  by_cases hv0 : v = 0
  · simp [hv0, hx_col.mpr hv0] at hsound
  · exact hv0 (by simpa [mt hx_col.mp hv0] using hsound)

/-- No column `limitSet.cantorColumn i` of the Kleene–Post limit set is computable. -/
theorem not_computablePred_cantorColumn_limitSet (i : ℕ) :
    ¬ ComputablePred (· ∈ limitSet.cantorColumn i) := fun hcomp ↦
  not_cantorColumn_limitSet_turingReducible_complColumn i
    (((Set.partrec_oracle_iff _).mpr hcomp).turingReducible)

/-- `(∅ : Set ℕ).jump` is not Turing reducible to any `limitSet.complColumn i`. -/
theorem not_jump_empty_turingReducible_complColumn_limitSet (i : ℕ) :
    ¬ (∅ : Set ℕ).jump.oracle ≤ᵀ (limitSet.complColumn i).oracle := fun hJ ↦
  not_cantorColumn_limitSet_turingReducible_complColumn i
    ((cantorColumn_limitSet_turingReducible_jump_empty i).trans hJ)

end TauCeti.KleenePost

/-! ### Degree-theoretic consequences: antichains, Boolean embeddings, and infinite chains -/

namespace TuringDegree

open TauCeti.KleenePost

/-- The `i`-th **Kleene–Post degree** `d_i := ofSet (limitSet.cantorColumn i)`. -/
noncomputable def kleenePost (i : ℕ) : TuringDegree := ofSet (limitSet.cantorColumn i)

/-- Definitional unfolding of `TuringDegree.kleenePost`. -/
theorem kleenePost_def (i : ℕ) : kleenePost i = ofSet (limitSet.cantorColumn i) := (rfl)

/-- Every Kleene–Post degree `kleenePost i` is a total Turing degree. -/
theorem isTotal_kleenePost (i : ℕ) : (kleenePost i).IsTotal := isTotal_ofSet _

/-- The Turing degree of `limitSet` lies at or below `ofSet (∅ : Set ℕ).jump`. -/
theorem ofSet_limitSet_le_ofSet_jump_empty : ofSet limitSet ≤ ofSet (∅ : Set ℕ).jump :=
  ofSet_le_ofSet_iff.mpr limitSet_turingReducible_jump_empty

/-- Every complementary-column set `limitSet.complColumn i` has degree strictly below `0'`. -/
theorem ofSet_complColumn_limitSet_lt_ofSet_jump_empty (i : ℕ) :
    ofSet (limitSet.complColumn i) < ofSet (∅ : Set ℕ).jump :=
  lt_iff_le_not_ge.mpr
    ⟨ofSet_le_ofSet_iff.mpr (complColumn_limitSet_turingReducible_jump_empty i), by
      simpa only [ofSet_le_ofSet_iff] using not_jump_empty_turingReducible_complColumn_limitSet i⟩

/-- Every Kleene–Post degree `kleenePost i` lies strictly above `⊥`. -/
theorem bot_lt_kleenePost (i : ℕ) : ⊥ < kleenePost i :=
  bot_lt_iff_ne_bot.mpr (mt ofSet_eq_bot_iff.mp (not_computablePred_cantorColumn_limitSet i))

/-- Every Kleene–Post degree `kleenePost i` lies strictly below `ofSet (∅ : Set ℕ).jump`. -/
theorem kleenePost_lt_ofSet_jump_empty (i : ℕ) : kleenePost i < ofSet (∅ : Set ℕ).jump := by
  rcases eq_or_ne i 0 with rfl | hi0
  · exact (ofSet_le_ofSet_iff.mpr
      (limitSet.turingReducible_cantorColumn_complColumn (by decide : 0 ≠ 1))).trans_lt
      (ofSet_complColumn_limitSet_lt_ofSet_jump_empty 1)
  · exact (ofSet_le_ofSet_iff.mpr
      (limitSet.turingReducible_cantorColumn_complColumn hi0)).trans_lt
      (ofSet_complColumn_limitSet_lt_ofSet_jump_empty 0)

/-- Every Kleene–Post degree `kleenePost i` lies strictly between `⊥` and `0'`. -/
theorem bot_lt_kleenePost_and_lt_ofSet_jump_empty (i : ℕ) :
    ⊥ < kleenePost i ∧ kleenePost i < ofSet (∅ : Set ℕ).jump :=
  ⟨bot_lt_kleenePost i, kleenePost_lt_ofSet_jump_empty i⟩

/-- Every Kleene–Post degree belongs to `Set.Ioo ⊥ (ofSet (∅ : Set ℕ).jump)`. -/
theorem kleenePost_mem_Ioo (i : ℕ) : kleenePost i ∈ Set.Ioo ⊥ (ofSet (∅ : Set ℕ).jump) :=
  bot_lt_kleenePost_and_lt_ofSet_jump_empty i

/-- Whenever `i ∉ F`, `F.sup kleenePost ≤ ofSet (limitSet.complColumn i)`. -/
theorem sup_kleenePost_le_ofSet_complColumn {F : Finset ℕ} {i : ℕ} (hi : i ∉ F) :
    F.sup kleenePost ≤ ofSet (limitSet.complColumn i) :=
  Finset.sup_le fun j hj ↦ show kleenePost j ≤ _ from
    ofSet_le_ofSet_iff.mpr
      (limitSet.turingReducible_cantorColumn_complColumn (ne_of_mem_of_not_mem hj hi))

/-- **Finite-join avoidance**: for every `F : Finset ℕ` and `i ∉ F`, `¬ kleenePost i ≤ F.sup …`. -/
theorem not_kleenePost_le_sup (F : Finset ℕ) {i : ℕ} (hi : i ∉ F) :
    ¬ kleenePost i ≤ F.sup kleenePost := fun hle ↦
  not_cantorColumn_limitSet_turingReducible_complColumn i
    (ofSet_le_ofSet_iff.mp (hle.trans (sup_kleenePost_le_ofSet_complColumn hi)))

/-- Distinct indices yield incomparable Kleene–Post degrees. -/
theorem not_kleenePost_le_kleenePost {i j : ℕ} (hij : i ≠ j) : ¬ kleenePost i ≤ kleenePost j := by
  simpa using not_kleenePost_le_sup {j} (Finset.notMem_singleton.mpr hij)

/-- The sequence `kleenePost : ℕ → TuringDegree` is injective. -/
theorem kleenePost_injective : Function.Injective kleenePost := fun i j hij ↦
  by_contra fun hne ↦ not_kleenePost_le_kleenePost (i := i) (j := j) hne hij.le

/-- The Kleene–Post degrees are pairwise Turing incomparable. -/
theorem pairwise_incomparable_kleenePost :
    Pairwise fun i j ↦ ¬ kleenePost i ≤ kleenePost j ∧ ¬ kleenePost j ≤ kleenePost i :=
  fun i j hij ↦ ⟨not_kleenePost_le_kleenePost (i := i) (j := j) hij,
    not_kleenePost_le_kleenePost (i := j) (j := i) hij.symm⟩

/-- The range `Set.range kleenePost` is an antichain in `(TuringDegree, ≤)`. -/
theorem isAntichain_range_kleenePost : IsAntichain (· ≤ ·) (Set.range kleenePost) := by
  rintro d₁ ⟨i, rfl⟩ d₂ ⟨j, rfl⟩ hne
  exact not_kleenePost_le_kleenePost fun hij ↦ hne (congrArg kleenePost hij)

/-- The antichain `Set.range kleenePost` is countably infinite. -/
theorem infinite_range_kleenePost : (Set.range kleenePost).Infinite :=
  Set.infinite_range_of_injective kleenePost_injective

/-- A Kleene–Post degree `kleenePost i` lies below `G.sup kleenePost` if and only if `i ∈ G`. -/
@[simp, grind =] theorem kleenePost_le_sup_iff {i : ℕ} {G : Finset ℕ} :
    kleenePost i ≤ G.sup kleenePost ↔ i ∈ G :=
  ⟨fun hle ↦ by_contra fun hiG ↦ not_kleenePost_le_sup G hiG hle, Finset.le_sup⟩

/-- Finite joins of Kleene–Post degrees reflect subset inclusion. -/
@[grind =] theorem sup_kleenePost_le_iff {F G : Finset ℕ} :
    F.sup kleenePost ≤ G.sup kleenePost ↔ F ⊆ G := by simp [Finset.subset_iff]

/-- **Kleene–Post semilattice embedding**: `F ↦ F.sup kleenePost` embeds `Finset ℕ`. -/
noncomputable def kleenePostFinsetEmbedding : Finset ℕ ↪o TuringDegree :=
  OrderEmbedding.ofMapLEIff (fun F ↦ F.sup kleenePost) fun _ _ ↦ sup_kleenePost_le_iff

/-- Definitional unfolding of `TuringDegree.kleenePostFinsetEmbedding`. -/
theorem kleenePostFinsetEmbedding_def :
    kleenePostFinsetEmbedding =
      OrderEmbedding.ofMapLEIff (fun F ↦ F.sup kleenePost) fun _ _ ↦ sup_kleenePost_le_iff := (rfl)

/-- Evaluation of `kleenePostFinsetEmbedding` on a finite index set `F : Finset ℕ`. -/
@[simp, grind =] theorem kleenePostFinsetEmbedding_apply (F : Finset ℕ) :
    kleenePostFinsetEmbedding F = F.sup kleenePost := (rfl)

/-- `kleenePostFinsetEmbedding` maps `∅` to the computable bottom degree `⊥`. -/
@[grind =] theorem kleenePostFinsetEmbedding_empty : kleenePostFinsetEmbedding ∅ = ⊥ := by simp

/-- `kleenePostFinsetEmbedding` maps singleton `{i}` to `kleenePost i`. -/
@[grind =] theorem kleenePostFinsetEmbedding_singleton (i : ℕ) :
    kleenePostFinsetEmbedding {i} = kleenePost i := by simp

/-- `kleenePostFinsetEmbedding` preserves binary unions as degree suprema `⊔`. -/
@[grind =] theorem kleenePostFinsetEmbedding_union (F G : Finset ℕ) :
    kleenePostFinsetEmbedding (F ∪ G) =
      kleenePostFinsetEmbedding F ⊔ kleenePostFinsetEmbedding G := by simp [Finset.sup_union]

/-- Every image `kleenePostFinsetEmbedding F` is a total Turing degree. -/
theorem isTotal_kleenePostFinsetEmbedding (F : Finset ℕ) :
    (kleenePostFinsetEmbedding F).IsTotal := by
  classical
  rw [kleenePostFinsetEmbedding_apply]
  induction F using Finset.induction_on with
  | empty => simpa using isTotal_bot
  | insert i G _ ih => rw [Finset.sup_insert]; exact (isTotal_kleenePost i).sup ih

/-- Every finite join `kleenePostFinsetEmbedding F` lies strictly below `ofSet (∅ : Set ℕ).jump`. -/
theorem kleenePostFinsetEmbedding_lt_ofSet_jump_empty (F : Finset ℕ) :
    kleenePostFinsetEmbedding F < ofSet (∅ : Set ℕ).jump := by
  obtain ⟨m, hm⟩ := Finset.exists_notMem F
  exact (sup_kleenePost_le_ofSet_complColumn hm).trans_lt
    (ofSet_complColumn_limitSet_lt_ofSet_jump_empty m)

/-- **Finite Boolean algebra embedding**: for every `n : ℕ`, restricting
`kleenePostFinsetEmbedding` embeds `Set (Fin n)` into `[⊥, ofSet (∅ : Set ℕ).jump)`. -/
noncomputable def kleenePostFinSetEmbedding (n : ℕ) : Set (Fin n) ↪o TuringDegree :=
  OrderEmbedding.ofMapLEIff
    (fun S ↦ kleenePostFinsetEmbedding ((Set.toFinite S).toFinset.map Fin.valEmbedding))
    fun S T ↦ by
      rw [kleenePostFinsetEmbedding.le_iff_le]
      refine ⟨fun hsub i hiS ↦ ?_, fun hST x hx ↦ ?_⟩
      · obtain ⟨j, hjT, hij⟩ := Finset.mem_map.mp
          (hsub (Finset.mem_map.mpr ⟨i, (Set.Finite.mem_toFinset _).mpr hiS, rfl⟩))
        exact Fin.valEmbedding.injective hij ▸ (Set.Finite.mem_toFinset _).mp hjT
      · obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_map.mpr
          ⟨i, (Set.Finite.mem_toFinset _).mpr (hST ((Set.Finite.mem_toFinset _).mp hiS)), rfl⟩

/-- Evaluation of `kleenePostFinSetEmbedding n` on a subset `S : Set (Fin n)`. -/
@[simp, grind =] theorem kleenePostFinSetEmbedding_apply (n : ℕ) (S : Set (Fin n)) :
    kleenePostFinSetEmbedding n S =
      ((Set.toFinite S).toFinset.map Fin.valEmbedding).sup kleenePost := (rfl)

/-- `kleenePostFinSetEmbedding n` maps `∅` to `⊥`. -/
@[grind =] theorem kleenePostFinSetEmbedding_empty (n : ℕ) :
    kleenePostFinSetEmbedding n ∅ = ⊥ := by simp

/-- `kleenePostFinSetEmbedding n` preserves the bottom element `⊥` of `Set (Fin n)`. -/
theorem kleenePostFinSetEmbedding_bot (n : ℕ) : kleenePostFinSetEmbedding n ⊥ = ⊥ :=
  kleenePostFinSetEmbedding_empty n

/-- `kleenePostFinSetEmbedding n` maps set union `∪` to degree supremum `⊔`. -/
@[grind =] theorem kleenePostFinSetEmbedding_union (n : ℕ) (S T : Set (Fin n)) :
    kleenePostFinSetEmbedding n (S ∪ T) =
      kleenePostFinSetEmbedding n S ⊔ kleenePostFinSetEmbedding n T := by
  have hmap : (Set.toFinite (S ∪ T)).toFinset.map Fin.valEmbedding =
      (Set.toFinite S).toFinset.map Fin.valEmbedding ∪
        (Set.toFinite T).toFinset.map Fin.valEmbedding := by ext m; simp [or_and_right, exists_or]
  rw [kleenePostFinSetEmbedding_apply, hmap, Finset.sup_union]; rfl

/-- `kleenePostFinSetEmbedding n` preserves binary suprema `⊔` on `Set (Fin n)`. -/
theorem kleenePostFinSetEmbedding_sup (n : ℕ) (S T : Set (Fin n)) :
    kleenePostFinSetEmbedding n (S ⊔ T) =
      kleenePostFinSetEmbedding n S ⊔ kleenePostFinSetEmbedding n T :=
  kleenePostFinSetEmbedding_union n S T

/-- Every image `kleenePostFinSetEmbedding n S` is a total Turing degree. -/
theorem isTotal_kleenePostFinSetEmbedding (n : ℕ) (S : Set (Fin n)) :
    (kleenePostFinSetEmbedding n S).IsTotal := isTotal_kleenePostFinsetEmbedding _

/-- Every image `kleenePostFinSetEmbedding n S` lies strictly below `ofSet (∅ : Set ℕ).jump`. -/
theorem kleenePostFinSetEmbedding_lt_ofSet_jump_empty (n : ℕ) (S : Set (Fin n)) :
    kleenePostFinSetEmbedding n S < ofSet (∅ : Set ℕ).jump :=
  kleenePostFinsetEmbedding_lt_ofSet_jump_empty _

/-! ### Strictly increasing and decreasing infinite chains below `0'` -/

/-- **Strictly increasing chain below `0'`**: `k ↦ (Finset.range (k + 1)).sup kleenePost`. -/
theorem strictMono_sup_range_succ_kleenePost :
    StrictMono fun k : ℕ ↦ (Finset.range (k + 1)).sup kleenePost := fun k₁ k₂ hk ↦
  kleenePostFinsetEmbedding.strictMono <| lt_of_le_not_ge (Finset.range_mono (by omega)) fun hsub ↦
    by have := Finset.mem_range.mp (hsub (Finset.mem_range.mpr (show k₁ + 1 < k₂ + 1 by omega)))
       omega

/-- Every `(Finset.range (k + 1)).sup kleenePost` lies in `Set.Ioo ⊥ (ofSet (∅ : Set ℕ).jump)`. -/
theorem sup_range_succ_kleenePost_mem_Ioo (k : ℕ) :
    (Finset.range (k + 1)).sup kleenePost ∈ Set.Ioo ⊥ (ofSet (∅ : Set ℕ).jump) :=
  ⟨(bot_lt_kleenePost 0).trans_le (Finset.le_sup (Finset.mem_range.mpr (Nat.succ_pos k))),
    kleenePostFinsetEmbedding_lt_ofSet_jump_empty (Finset.range (k + 1))⟩

/-- **Strictly decreasing infinite chain below `0'`**: the tail-column degree sequence
`k ↦ ofSet (limitSet.tailColumns (k + 1))` is strictly decreasing in `TuringDegree`. -/
theorem strictAnti_ofSet_tailColumns_succ_limitSet :
    StrictAnti fun k : ℕ ↦ ofSet (limitSet.tailColumns (k + 1)) :=
  strictAnti_nat_of_succ_lt fun k ↦ lt_iff_le_not_ge.mpr
    ⟨ofSet_le_ofSet_iff.mpr (limitSet.tailColumns_turingReducible_tailColumns (Nat.le_succ _)),
      fun hge ↦ not_cantorColumn_limitSet_turingReducible_complColumn (k + 1)
        (((limitSet.turingReducible_cantorColumn_tailColumns (k + 1)).trans
          (ofSet_le_ofSet_iff.mp hge)).trans
          (limitSet.tailColumns_turingReducible_complColumn (Nat.lt_succ_self (k + 1))))⟩

/-- Every `ofSet (limitSet.tailColumns (k + 1))` lies in `Set.Ioo ⊥ (ofSet (∅ : Set ℕ).jump)`. -/
theorem ofSet_tailColumns_succ_limitSet_mem_Ioo (k : ℕ) :
    ofSet (limitSet.tailColumns (k + 1)) ∈ Set.Ioo ⊥ (ofSet (∅ : Set ℕ).jump) :=
  ⟨(bot_lt_kleenePost (k + 1)).trans_le
      (ofSet_le_ofSet_iff.mpr (limitSet.turingReducible_cantorColumn_tailColumns (k + 1))),
    (ofSet_le_ofSet_iff.mpr
      (limitSet.tailColumns_turingReducible_complColumn (Nat.succ_pos k))).trans_lt
      (ofSet_complColumn_limitSet_lt_ofSet_jump_empty 0)⟩

/-- The strict order `<` on `TuringDegree` is not well-founded. -/
theorem not_wellFounded_lt :
    ¬ WellFounded ((· < ·) : TuringDegree → TuringDegree → Prop) := fun hwf ↦ by
  let f : ℕ → TuringDegree := fun k ↦ ofSet (limitSet.tailColumns (k + 1))
  obtain ⟨k, hk⟩ := hwf.min_mem (Set.range f) ⟨f 0, 0, rfl⟩
  exact hwf.not_lt_min (Set.range f) ⟨k + 1, rfl⟩
    (hk ▸ strictAnti_ofSet_tailColumns_succ_limitSet (Nat.lt_succ_self k))

/-- The strict order `<` on `{d : TuringDegree // d.IsTotal}` is not well-founded. -/
theorem not_wellFounded_lt_isTotal :
    ¬ WellFounded ((· < ·) :
      {d : TuringDegree // d.IsTotal} → {d : TuringDegree // d.IsTotal} → Prop) := fun hwf ↦ by
  let f : ℕ → {d : TuringDegree // d.IsTotal} :=
    fun k ↦ ⟨ofSet (limitSet.tailColumns (k + 1)), isTotal_ofSet _⟩
  obtain ⟨k, hk⟩ := hwf.min_mem (Set.range f) ⟨f 0, 0, rfl⟩
  exact hwf.not_lt_min (Set.range f) ⟨k + 1, rfl⟩
    (hk ▸ strictAnti_ofSet_tailColumns_succ_limitSet (Nat.lt_succ_self k))

end TuringDegree
