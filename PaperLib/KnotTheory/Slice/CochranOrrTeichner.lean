module

public import PaperLib.KnotTheory.FloerHomology.SliceConcordance
public import PaperLib.KnotTheory.SeifertMatrix.Robertello
public import PaperLib.KnotTheory.Slice.CassonGordonMetabelian
public import PaperLib.KnotTheory.TristramLevine.PrimePower
public import PaperLib.Meta.Megatheorem
public import TauCeti.KnotTheory.Slice.Freedman

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cochran–Orr–Teichner Solvable Concordance Filtration, $L^2$-Signature Defects, and Freedman Slice

This module develops the algebraic, group-theoretic, and geometric foundations of the
Cochran–Orr–Teichner $(n)$- and $(n.5)$-solvable knot concordance filtration, Cheeger–Gromov von
Neumann $L^2$-signature defects, Levine's stabilized algebraic concordance group, Freedman's
$\Delta_K(t) = 1$ topological sliceness pillar, and Hedden's non-smoothly-slice Whitehead double
witness:

1. **Rational derived series $G^{(n)}_r$ and PTFA groups**: `abTorsionSubgroup`,
   `rationalDerivedStep`, `rationalDerivedSeries`, monotonicity, comparison `G^{(n)} ≤ G^{(n)}_r`,
   homomorphism functoriality, vanishing `G^{(n+1)}_r = ⊥` on torsion-free abelian groups (including
   `Multiplicative ℤ`), and `IsPTFAGroup`.
2. **Half-integer COT filtration stages, equivariant Lagrangians, and Cheeger–Gromov defects**:
   linearly ordered half-step index type `CotStage` (`whole n < half n < whole (n + 1)`), abstract
   concordance filtration carrier `CotSolvableFiltration` with `kernel` and `successiveQuotient`,
   equivariant Hermitian intersection forms `EquivariantIntersectionForm` with $(n)$-Lagrangian
   duals preserved down solvable quotients, and `cheegerGromovDefect`.
3. **Levine algebraic concordance group and low-stage identifications**: constructive abelian group
   `LevineConcordanceGroup`, surjective Arf homomorphism `levineArfHom`, signature homomorphism
   `levineSignatureHom`, low-stage filtration `levineCotFiltration` identifying $\mathcal{F}_0 =
   \{\mathrm{Arf} = 0\}$ and $\mathcal{F}_{0.5} = \{0\}$ (`cot_filtration_subgroups_low_stages`),
   plus explicit infinite-order and exact-order-$2$ elements in $\mathcal{F}_0 / \mathcal{F}_{0.5}$.
4. **Freedman topological sliceness and Whitehead double separation**: atomic published pillars
   `freedman_alexander_one_topologically_slice` (discharging `TauCeti.FreedmanSliceTheorem`) and
   `hedden_whitehead_double_trefoil_tau`, base-case verification `unknot_freedman_and_tau_base`,
   and `@[megatheorem_corollary]` consequences `cot_infinite_quotients_and_freedman_slice` and
   `exists_perfectCommutator_topologicallySlice_not_smoothlySlice`.

## Main declarations

* `PaperLib.KnotTheory.Slice.rationalDerivedStep`,
  `PaperLib.KnotTheory.Slice.rationalDerivedSeries`,
  `PaperLib.KnotTheory.Slice.IsPTFAGroup`.
* `PaperLib.KnotTheory.Slice.CotStage`, `PaperLib.KnotTheory.Slice.CotSolvableFiltration`,
  `PaperLib.KnotTheory.Slice.EquivariantIntersectionForm`,
  `PaperLib.KnotTheory.Slice.cheegerGromovDefect`.
* `PaperLib.KnotTheory.Slice.LevineConcordanceGroup`, `PaperLib.KnotTheory.Slice.levineArfHom`,
  `PaperLib.KnotTheory.Slice.levineSignatureHom`,
  `PaperLib.KnotTheory.Slice.levineCotFiltration`,
  `PaperLib.KnotTheory.Slice.cot_filtration_subgroups_low_stages`.
* `PaperLib.KnotTheory.Slice.unknot_freedman_and_tau_base`,
  `PaperLib.KnotTheory.Slice.freedman_alexander_one_topologically_slice`,
  `PaperLib.KnotTheory.Slice.hedden_whitehead_double_trefoil_tau`,
  `PaperLib.KnotTheory.Slice.freedmanSliceTheorem_holds`,
  `PaperLib.KnotTheory.Slice.cot_infinite_quotients_and_freedman_slice`,
  `PaperLib.KnotTheory.Slice.exists_perfectCommutator_topologicallySlice_not_smoothlySlice`.

## References

* J. Levine, *Knot cobordism groups in codimension two* (1969), Comment. Math. Helv.,
  doi:10.1007/bf02564525.
* J. Levine, *Invariants of knot cobordism* (1969), Invent. Math., doi:10.1007/bf01404613.
* M. H. Freedman, *The topology of four-dimensional manifolds* (1982), J. Differential Geom. 17,
  357–453, doi:10.4310/jdg/1214437136.
* J. Cheeger and M. Gromov, *Bounds on the von Neumann dimension of $L^2$-cohomology and the
  Gauss–Bonnet theorem for open manifolds* (1985), J. Differential Geom.,
  doi:10.4310/jdg/1214439461.
* M. H. Freedman and F. Quinn, *Topology of 4-Manifolds* (1990), Princeton Math. Ser. 39,
  Princeton Univ. Press, doi:10.1515/9781400861064.
* T. D. Cochran, K. E. Orr, and P. Teichner, *Knot concordance, Whitney towers and
  $L^2$-signatures* (2003), Ann. of Math. (2) 157, 433–519, doi:10.4007/annals.2003.157.433.
* P. Ozsváth and Z. Szabó, *Knot Floer homology and the four-ball genus* (2003), Geom. Topol. 7,
  615–639, doi:10.2140/gt.2003.7.615.
* S. L. Harvey, *Higher-order polynomial invariants of 3-manifolds giving lower bounds for the
  Thurston norm* (2005), Topology, doi:10.1016/j.top.2005.03.001.
* M. Hedden, *Knot Floer homology of Whitehead doubles* (2007), Geom. Topol. 11, 2277–2338,
  doi:10.2140/gt.2007.11.2277.
* C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link Floer homology*
  (2007), Geom. Topol. 11, 2339–2412, doi:10.2140/gt.2007.11.2339.
-/

public section

noncomputable section

open Matrix Metric LaurentPolynomial Set Topology
open scoped Manifold

namespace PaperLib.KnotTheory.Slice

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

universe u v

/-! ### 1. Rational Derived Series $G^{(n)}_r$ and PTFA Groups -/

section RationalDerivedSeries

/-- Torsion preimage subgroup $\{x \in H \mid \mathrm{IsOfFinOrder}(\mathrm{ab}(x))\}$ of a group
`H`, cutting out elements whose image in the abelianization $H / [H, H]$ has finite order. -/
def abTorsionSubgroup (H : Type u) [Group H] : Subgroup H where
  carrier := {x : H | IsOfFinOrder (Group.Abelianization.of x)}
  one_mem' := by
    simp only [mem_ofPred_eq, map_one]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
  mul_mem' {x y} hx hy := by
    simp only [mem_ofPred_eq, map_mul] at hx hy ⊢
    exact Commute.isOfFinOrder_mul (mul_comm _ _) hx hy
  inv_mem' {x} hx := by
    simp only [mem_ofPred_eq, map_inv] at hx ⊢
    exact hx.inv

/-- Membership in `abTorsionSubgroup H` holds iff some positive power `x ^ k` (`0 < k`) lies in
`commutator H`. -/
theorem mem_abTorsionSubgroup_iff {H : Type u} [Group H] (x : H) :
    x ∈ abTorsionSubgroup H ↔ ∃ k : ℕ, 0 < k ∧ x ^ k ∈ commutator H := by
  change IsOfFinOrder (Group.Abelianization.of x) ↔ _
  rw [isOfFinOrder_iff_pow_eq_one]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← map_pow, ← MonoidHom.mem_ker, Group.Abelianization.ker_of]

/-- One step $H \mapsto H^{(1)}_r$ of Harvey's / Cochran–Orr–Teichner's **rational derived series**
inside an ambient group `G`: elements `g ∈ H` whose positive power in `H` lies in `[H, H]`. -/
def rationalDerivedStep {G : Type u} [Group G] (H : Subgroup G) : Subgroup G :=
  (abTorsionSubgroup H).map H.subtype

/-- Membership characterization for `rationalDerivedStep H`. -/
theorem mem_rationalDerivedStep_iff {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    g ∈ rationalDerivedStep H ↔
      ∃ (hg : g ∈ H) (k : ℕ), 0 < k ∧ (⟨g, hg⟩ : H) ^ k ∈ commutator H := by
  simp only [rationalDerivedStep, Subgroup.mem_map, mem_abTorsionSubgroup_iff, Subtype.exists,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨x, hx, ⟨k, hk, hcomm⟩, rfl⟩
    exact ⟨hx, k, hk, hcomm⟩
  · rintro ⟨hg, k, hk, hcomm⟩
    exact ⟨g, hg, ⟨k, hk, hcomm⟩, rfl⟩

/-- `rationalDerivedStep H` is always contained in `H`. -/
theorem rationalDerivedStep_le_self {G : Type u} [Group G] (H : Subgroup G) :
    rationalDerivedStep H ≤ H := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- Monotonicity of `rationalDerivedStep` with respect to subgroup inclusion `H₁ ≤ H₂`. -/
theorem rationalDerivedStep_mono {G : Type u} [Group G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    rationalDerivedStep H₁ ≤ rationalDerivedStep H₂ := by
  intro g hg
  obtain ⟨hg₁, k, hk, hcomm⟩ := (mem_rationalDerivedStep_iff H₁ g).mp hg
  refine (mem_rationalDerivedStep_iff H₂ g).mpr ⟨h hg₁, k, hk, ?_⟩
  let ι : H₁ →* H₂ := Subgroup.inclusion h
  have hle : (commutator H₁).map ι ≤ commutator H₂ := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have hpow : ι ((⟨g, hg₁⟩ : H₁) ^ k) = (⟨g, h hg₁⟩ : H₂) ^ k := by
    rw [map_pow]
    rfl
  exact hpow ▸ hle (Subgroup.mem_map_of_mem ι hcomm)

/-- Cochran–Orr–Teichner **rational derived series** $G^{(n)}_r$ (`n : ℕ`) of a group `G`. -/
def rationalDerivedSeries (G : Type u) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => rationalDerivedStep (rationalDerivedSeries G n)

/-- Stage `0` of `rationalDerivedSeries` is the whole group `⊤`. -/
@[simp, grind =]
theorem rationalDerivedSeries_zero (G : Type u) [Group G] :
    rationalDerivedSeries G 0 = ⊤ := by rfl

/-- Stage `n + 1` of `rationalDerivedSeries` applies `rationalDerivedStep`. -/
@[simp, grind =]
theorem rationalDerivedSeries_succ (G : Type u) [Group G] (n : ℕ) :
    rationalDerivedSeries G (n + 1) = rationalDerivedStep (rationalDerivedSeries G n) := by rfl

/-- `rationalDerivedSeries G` is a decreasing (`Antitone`) subgroup filtration of `G`. -/
theorem antitone_rationalDerivedSeries (G : Type u) [Group G] :
    Antitone (rationalDerivedSeries G) :=
  antitone_nat_of_succ_le fun n ↦ rationalDerivedStep_le_self (rationalDerivedSeries G n)

/-- The classical derived series `Subgroup.derivedSeries G n` is contained in
`rationalDerivedSeries G n` for every `n : ℕ`. -/
theorem derivedSeries_le_rationalDerivedSeries (G : Type u) [Group G] :
    ∀ n : ℕ, Subgroup.derivedSeries G n ≤ rationalDerivedSeries G n
  | 0 => le_rfl
  | n + 1 => by
      have ih := derivedSeries_le_rationalDerivedSeries G n
      have hcomm : ⁅Subgroup.derivedSeries G n, Subgroup.derivedSeries G n⁆ ≤
          ⁅rationalDerivedSeries G n, rationalDerivedSeries G n⁆ :=
        Subgroup.commutator_mono ih ih
      refine hcomm.trans ?_
      rw [Subgroup.commutator_le]
      intro a ha b hb
      rw [commutatorElement_def]
      have hab : a * b * a⁻¹ * b⁻¹ ∈ rationalDerivedSeries G n :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha))
          (Subgroup.inv_mem _ hb)
      refine (mem_rationalDerivedStep_iff (rationalDerivedSeries G n) _).mpr
        ⟨hab, 1, Nat.one_pos, ?_⟩
      rw [pow_one, commutator_def]
      have hsub : (⟨a * b * a⁻¹ * b⁻¹, hab⟩ : rationalDerivedSeries G n) =
          (⟨a, ha⟩ : rationalDerivedSeries G n) * ⟨b, hb⟩ * (⟨a, ha⟩)⁻¹ * (⟨b, hb⟩)⁻¹ := by
        ext; rfl
      rw [hsub, ← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Group homomorphisms map `rationalDerivedSeries G n` into `rationalDerivedSeries K n`. -/
theorem map_rationalDerivedSeries_le {G : Type u} {K : Type v} [Group G] [Group K]
    (φ : G →* K) :
    ∀ n : ℕ, (rationalDerivedSeries G n).map φ ≤ rationalDerivedSeries K n
  | 0 => le_top
  | n + 1 => by
      rintro y ⟨g, hg, rfl⟩
      obtain ⟨hg_mem, k, hk, hcomm⟩ :=
        (mem_rationalDerivedStep_iff (rationalDerivedSeries G n) g).mp hg
      have ih := map_rationalDerivedSeries_le φ n
      have hφg : φ g ∈ rationalDerivedSeries K n := ih (Subgroup.mem_map_of_mem φ hg_mem)
      refine (mem_rationalDerivedStep_iff (rationalDerivedSeries K n) (φ g)).mpr
        ⟨hφg, k, hk, ?_⟩
      let ψ : rationalDerivedSeries G n →* rationalDerivedSeries K n :=
        (φ.comp (rationalDerivedSeries G n).subtype).codRestrict (rationalDerivedSeries K n)
          fun x ↦ ih (Subgroup.mem_map_of_mem φ x.2)
      have hle : (commutator (rationalDerivedSeries G n)).map ψ ≤
          commutator (rationalDerivedSeries K n) := by
        rw [commutator_def, commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      have hpow : ψ ((⟨g, hg_mem⟩ : rationalDerivedSeries G n) ^ k) =
          (⟨φ g, hφg⟩ : rationalDerivedSeries K n) ^ k := by
        rw [map_pow]
        rfl
      exact hpow ▸ hle (Subgroup.mem_map_of_mem ψ hcomm)

/-- On a commutative torsion-free group `G`, `rationalDerivedSeries G (n + 1) = ⊥` for all `n`. -/
theorem rationalDerivedSeries_succ_eq_bot_of_comm_torsionFree (G : Type u) [CommGroup G]
    (htf : ∀ (g : G) (k : ℕ), 0 < k → g ^ k = 1 → g = 1) (n : ℕ) :
    rationalDerivedSeries G (n + 1) = ⊥ := by
  have h1 : rationalDerivedSeries G 1 = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    obtain ⟨hg0, k, hk, hcomm⟩ := (mem_rationalDerivedStep_iff ⊤ g).mp hg
    have htriv : commutator (⊤ : Subgroup G) = ⊥ := by
      rw [commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro a _ b _
      rw [commutatorElement_def, Subgroup.mem_bot]
      calc
        a * b * a⁻¹ * b⁻¹ = (b * a) * a⁻¹ * b⁻¹ := by rw [mul_comm a b]
        _ = b * (a * a⁻¹) * b⁻¹ := by rw [mul_assoc b a a⁻¹]
        _ = 1 := by simp
    rw [htriv, Subgroup.mem_bot] at hcomm
    have hpow : g ^ k = 1 := congrArg Subtype.val hcomm
    exact Subgroup.mem_bot.mpr (htf g k hk hpow)
  exact eq_bot_mono (antitone_rationalDerivedSeries G (Nat.succ_le_succ (Nat.zero_le n))) h1

/-- A group `G` is **poly-torsion-free-abelian (PTFA)** in the sense of Cochran–Orr–Teichner (2003,
Definition 2.1) if its rational derived series terminates at `⊥` in finitely many steps. -/
def IsPTFAGroup (G : Type u) [Group G] : Prop :=
  ∃ d : ℕ, rationalDerivedSeries G d = ⊥

/-- `Multiplicative ℤ` has `rationalDerivedSeries (Multiplicative ℤ) 1 = ⊥` and is PTFA. -/
theorem isPTFAGroup_multiplicative_int : IsPTFAGroup (Multiplicative ℤ) :=
  ⟨1, rationalDerivedSeries_succ_eq_bot_of_comm_torsionFree (Multiplicative ℤ)
    (fun g k hk hpow ↦ by
      apply Multiplicative.toAdd.injective
      have h0 : (k : ℤ) * Multiplicative.toAdd g = 0 := by
        simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
      rcases mul_eq_zero.mp h0 with hk0 | hg0
      · omega
      · exact hg0) 0⟩

end RationalDerivedSeries

/-! ### 2. Half-Integer COT Stages, Equivariant Lagrangians, and Cheeger–Gromov Defects -/

section CotFiltrationCarriers

/-- Half-integer filtration stage index `CotStage` for the Cochran–Orr–Teichner filtration:
`whole n` represents $(n)$-solvability ($\mathcal{F}_n$) and `half n` represents $(n.5)$-solvability
($\mathcal{F}_{n.5}$). -/
inductive CotStage : Type
  | whole (n : ℕ) : CotStage
  | half (n : ℕ) : CotStage
  deriving DecidableEq

/-- Default stage `whole 0` ($\mathcal{F}_0$). -/
instance instInhabitedCotStage : Inhabited CotStage := ⟨CotStage.whole 0⟩

/-- Order-preserving half-step encoding `CotStage → ℕ` (`whole n ↦ 2 * n`, `half n ↦ 2 * n + 1`). -/
@[expose]
def CotStage.toHalfSteps : CotStage → ℕ
  | whole n => 2 * n
  | half n => 2 * n + 1

/-- Evaluation of `CotStage.toHalfSteps` on `whole n`. -/
@[simp, grind =]
theorem CotStage.toHalfSteps_whole (n : ℕ) : (CotStage.whole n).toHalfSteps = 2 * n := by rfl

/-- Evaluation of `CotStage.toHalfSteps` on `half n`. -/
@[simp, grind =]
theorem CotStage.toHalfSteps_half (n : ℕ) : (CotStage.half n).toHalfSteps = 2 * n + 1 := by rfl

/-- Inverse decoding `ℕ → CotStage`. -/
def CotStage.ofHalfSteps (k : ℕ) : CotStage :=
  if k % 2 = 0 then CotStage.whole (k / 2) else CotStage.half (k / 2)

/-- `CotStage.toHalfSteps` and `CotStage.ofHalfSteps` form a bijection `CotStage ≃ ℕ`. -/
def CotStage.equivNat : CotStage ≃ ℕ where
  toFun := toHalfSteps
  invFun := ofHalfSteps
  left_inv s := by
    cases s with
    | whole n => simp [toHalfSteps, ofHalfSteps]
    | half n => simp [toHalfSteps, ofHalfSteps]; omega
  right_inv k := by
    simp only [ofHalfSteps]
    split_ifs with h <;> simp [toHalfSteps] <;> omega

/-- Canonical linear order on `CotStage` induced by `toHalfSteps`
(`whole 0 < half 0 < whole 1 < …`). -/
instance instLinearOrderCotStage : LinearOrder CotStage :=
  LinearOrder.lift' CotStage.toHalfSteps fun a b h ↦ by
    cases a with
    | whole m =>
        cases b with
        | whole n => dsimp [CotStage.toHalfSteps] at h; exact congrArg CotStage.whole (by omega)
        | half n => dsimp [CotStage.toHalfSteps] at h; omega
    | half m =>
        cases b with
        | whole n => dsimp [CotStage.toHalfSteps] at h; omega
        | half n => dsimp [CotStage.toHalfSteps] at h; exact congrArg CotStage.half (by omega)

/-- For every `n : ℕ`, `CotStage.whole n < CotStage.half n`. -/
theorem CotStage.whole_lt_half (n : ℕ) : CotStage.whole n < CotStage.half n := by
  change 2 * n < 2 * n + 1
  omega

/-- For every `n : ℕ`, `CotStage.half n < CotStage.whole (n + 1)`. -/
theorem CotStage.half_lt_whole_succ (n : ℕ) : CotStage.half n < CotStage.whole (n + 1) := by
  change 2 * n + 1 < 2 * (n + 1)
  omega

/-- **Cochran–Orr–Teichner Solvable Concordance Filtration** on an abelian concordance group `C`:
an antitone `CotStage`-indexed family of subgroups
$\cdots \le \mathcal{F}_{n+1} \le \mathcal{F}_{n.5} \le \mathcal{F}_n \le \cdots \le \mathcal{F}_0
\le C$. -/
@[ext]
structure CotSolvableFiltration (C : Type u) [AddCommGroup C] where
  /-- Subgroup $\mathcal{F}_s \le C$ at stage `s : CotStage`. -/
  stage : CotStage → AddSubgroup C
  /-- Decreasing filtration law `s ≤ t → stage t ≤ stage s`. -/
  antitone' : Antitone stage

/-- Trivial (all-zero) `CotSolvableFiltration` on `C`. -/
instance instInhabitedCotSolvableFiltration (C : Type u) [AddCommGroup C] :
    Inhabited (CotSolvableFiltration C) :=
  ⟨⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩⟩

/-- Subgroup $\mathcal{F}_n$ at integer stage `n : ℕ`. -/
abbrev CotSolvableFiltration.wholeSubgroup {C : Type u} [AddCommGroup C]
    (F : CotSolvableFiltration C) (n : ℕ) : AddSubgroup C :=
  F.stage (CotStage.whole n)

/-- Subgroup $\mathcal{F}_{n.5}$ at half-integer stage `n.5` (`n : ℕ`). -/
abbrev CotSolvableFiltration.halfSubgroup {C : Type u} [AddCommGroup C]
    (F : CotSolvableFiltration C) (n : ℕ) : AddSubgroup C :=
  F.stage (CotStage.half n)

/-- Inclusion $\mathcal{F}_{n.5} \le \mathcal{F}_n$. -/
theorem CotSolvableFiltration.half_le_whole {C : Type u} [AddCommGroup C]
    (F : CotSolvableFiltration C) (n : ℕ) :
    F.halfSubgroup n ≤ F.wholeSubgroup n :=
  F.antitone' (CotStage.whole_lt_half n).le

/-- Inclusion $\mathcal{F}_{n+1} \le \mathcal{F}_{n.5}$. -/
theorem CotSolvableFiltration.whole_succ_le_half {C : Type u} [AddCommGroup C]
    (F : CotSolvableFiltration C) (n : ℕ) :
    F.wholeSubgroup (n + 1) ≤ F.halfSubgroup n :=
  F.antitone' (CotStage.half_lt_whole_succ n).le

/-- Intersection subgroup $\bigcap_{s} \mathcal{F}_s \le C$ of a `CotSolvableFiltration`. -/
def CotSolvableFiltration.kernel {C : Type u} [AddCommGroup C]
    (F : CotSolvableFiltration C) : AddSubgroup C :=
  ⨅ s : CotStage, F.stage s

/-- Successive abelian quotient group $\mathcal{F}_n / \mathcal{F}_{n.5}$ of a
`CotSolvableFiltration`. -/
abbrev CotSolvableFiltration.successiveQuotient {C : Type u} [AddCommGroup C]
    (F : CotSolvableFiltration C) (n : ℕ) : Type u :=
  F.wholeSubgroup n ⧸ (F.halfSubgroup n).addSubgroupOf (F.wholeSubgroup n)

/-- Equivariant Hermitian intersection form on a free module of even rank `2 * m` over an
involutive ring `R` (modeling $H_2(W; \mathbb{Z}[\pi])$ of a spin `4`-manifold `W`). -/
@[ext]
structure EquivariantIntersectionForm (R : Type u) [Ring R] [StarRing R] (m : ℕ) where
  /-- Underlying `(Fin m ⊕ Fin m)` Hermitian intersection matrix. -/
  matrix : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R
  /-- Hermitian symmetry `matrixᴴ = matrix`. -/
  conjTranspose_eq : matrixᴴ = matrix

/-- Standard hyperbolic metabolic `EquivariantIntersectionForm` $\bigl(\begin{smallmatrix} 0 & I_m
\\ I_m & 0 \end{smallmatrix}\bigr)$ over any involutive ring `R`. -/
def EquivariantIntersectionForm.hyperbolic (R : Type u) [Ring R] [StarRing R] (m : ℕ) :
    EquivariantIntersectionForm R m where
  matrix := Matrix.fromBlocks 0 1 1 0
  conjTranspose_eq := by
    ext (i | i) (j | j)
    · simp [Matrix.conjTranspose_apply]
    · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply]
      by_cases h : j = i
      · subst h; simp
      · have hij : i ≠ j := Ne.symm h
        simp [h, hij]
    · simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply]
      by_cases h : j = i
      · subst h; simp
      · have hij : i ≠ j := Ne.symm h
        simp [h, hij]
    · simp [Matrix.conjTranspose_apply]

/-- `EquivariantIntersectionForm R m` is inhabited by `hyperbolic R m`. -/
instance instInhabitedEquivariantIntersectionForm (R : Type u) [Ring R] [StarRing R] (m : ℕ) :
    Inhabited (EquivariantIntersectionForm R m) :=
  ⟨EquivariantIntersectionForm.hyperbolic R m⟩

/-- An `EquivariantIntersectionForm Q` admits an **$(n)$-Lagrangian with $(n)$-duals** along a
ring homomorphism `φ : R →+* S` (modeling $\mathbb{Z}[\pi] \to \mathbb{Z}[\pi / \pi^{(n)}_r]$)
when its base change `Q.matrix.map φ` has vanishing top-left block (Lagrangian) and identity
top-right dual pairing block. -/
def EquivariantIntersectionForm.HasLagrangianDuals {R : Type u} {S : Type v}
    [Ring R] [StarRing R] [Ring S] {m : ℕ}
    (Q : EquivariantIntersectionForm R m) (φ : R →+* S) : Prop :=
  (Q.matrix.map φ).toBlocks₁₁ = 0 ∧ (Q.matrix.map φ).toBlocks₁₂ = 1

/-- Every `hyperbolic R m` form admits Lagrangian duals over every ring map `φ : R →+* S`. -/
theorem EquivariantIntersectionForm.hasLagrangianDuals_hyperbolic {R : Type u} {S : Type v}
    [Ring R] [StarRing R] [Ring S] (m : ℕ) (φ : R →+* S) :
    (EquivariantIntersectionForm.hyperbolic R m).HasLagrangianDuals φ := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> simp [EquivariantIntersectionForm.hyperbolic,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply, apply_ite φ]

/-- Factoring a ring map `ψ = θ.comp φ` (modeling $\pi / \pi^{(n+1)}_r \twoheadrightarrow
\pi / \pi^{(n)}_r$) transfers `HasLagrangianDuals` downward along the solvable tower. -/
theorem EquivariantIntersectionForm.HasLagrangianDuals.of_comp {R : Type u} {S : Type v}
    {U : Type*} [Ring R] [StarRing R] [Ring S] [Ring U] {m : ℕ}
    {Q : EquivariantIntersectionForm R m} {φ : R →+* S} (θ : S →+* U)
    (hQ : Q.HasLagrangianDuals φ) :
    Q.HasLagrangianDuals (θ.comp φ) := by
  rcases hQ with ⟨h11, h12⟩
  refine ⟨?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun h11 i) j
    simpa [Matrix.toBlocks₁₁] using congrArg θ hij
  · ext i j
    have hij := congrFun (congrFun h12 i) j
    simpa [Matrix.toBlocks₁₂, Matrix.one_apply, apply_ite θ] using congrArg θ hij

/-- Cheeger–Gromov von Neumann $L^2$-signature defect $\rho^{(2)}(M_K, \phi) =
\sigma^{(2)}_\Gamma(W) - \sigma(W) \in \mathbb{R}$ of a bounding `4`-manifold `W`. -/
def cheegerGromovDefect (l2Signature : ℝ) (ordinarySignature : ℤ) : ℝ :=
  l2Signature - (ordinarySignature : ℝ)

/-- Novikov additivity of `cheegerGromovDefect` under boundary connected sum of `4`-manifolds, and
vanishing when $\sigma^{(2)}_\Gamma(W) = 0$ and $\sigma(W) = 0$ (as on an $(n.5)$-solution). -/
theorem cheegerGromovDefect_add_and_zero (s₁ s₂ : ℝ) (o₁ o₂ : ℤ) :
    cheegerGromovDefect (s₁ + s₂) (o₁ + o₂) =
      cheegerGromovDefect s₁ o₁ + cheegerGromovDefect s₂ o₂ ∧
    cheegerGromovDefect 0 0 = 0 := by
  simp only [cheegerGromovDefect, Int.cast_add, Int.cast_zero, sub_zero, and_true]
  ring

end CotFiltrationCarriers

/-! ### 3. Levine Algebraic Concordance Group and Low-Stage Identifications -/

section LevineConcordanceGroup

private lemma sEquivalent_orthogonalSum_assoc
    (X Y Z : TauCeti.KnotTheory.IntegralSquareMatrix) :
    TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
      (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X Y) Z)
      (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum Y Z)) := by
  rcases X with ⟨nx, VX⟩; rcases Y with ⟨ny, VY⟩; rcases Z with ⟨nz, VZ⟩
  simp only [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk]
  let e : Fin (nx + (ny + nz)) ≃ Fin ((nx + ny) + nz) :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
        ((Equiv.sumAssoc (Fin nx) (Fin ny) (Fin nz)).symm.trans
          ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)))
  have hsub :
      ((Matrix.fromBlocks
          ((Matrix.fromBlocks VX 0 0 VY).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) 0 0 VZ
        ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).submatrix e e =
        (Matrix.fromBlocks VX 0 0
          ((Matrix.fromBlocks VY 0 0 VZ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
        ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    obtain ⟨ix | iy, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨jx | jy, rfl⟩ := finSumFinEquiv.surjective j
    · simp [e]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective jy <;> simp [e]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective iy <;> simp [e]
    · obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective iy <;>
        obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective jy <;> simp [e]
  have hseq := TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_of_equiv e
    ((Matrix.fromBlocks
      ((Matrix.fromBlocks VX 0 0 VY).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) 0 0 VZ
    ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
  rwa [hsub] at hseq

private lemma sEquivalent_zero_orthogonalSum (X : TauCeti.KnotTheory.IntegralSquareMatrix) :
    TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
      (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum ⟨0, 0⟩ X) X := by
  rcases X with ⟨n, V⟩
  simp only [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk]
  let e : Fin n ≃ Fin (0 + n) := (finCongr (Nat.zero_add n)).symm
  have hsub :
      ((Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 V).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).submatrix e e = V := by
    ext i j
    have he : ∀ k : Fin n, finSumFinEquiv.symm (e k) = Sum.inr k := fun k ↦ by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      ext
      simp [e]
    simp [he]
  have hseq := TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_of_equiv e
    ((Matrix.fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℤ) 0 0 V).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
  rwa [hsub] at hseq

private lemma sEquivalent_orthogonalSum_zero (X : TauCeti.KnotTheory.IntegralSquareMatrix) :
    TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
      (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X ⟨0, 0⟩) X :=
  (TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm X ⟨0, 0⟩).trans
    (sEquivalent_zero_orthogonalSum X)

/-- Subtype of finite integral square matrices satisfying the unimodular knot Seifert condition
`IsKnotSeifertMatrix X.2` (`det(V - Vᵀ) = 1`). -/
abbrev KnotSeifertPair : Type :=
  {X : TauCeti.KnotTheory.IntegralSquareMatrix // TauCeti.KnotTheory.IsKnotSeifertMatrix X.2}

/-- Orthogonal sum operation on `KnotSeifertPair`. -/
abbrev KnotSeifertPair.orthogonalSum (X Y : KnotSeifertPair) : KnotSeifertPair :=
  ⟨TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X.1 Y.1, by
    rcases X with ⟨⟨m, V⟩, hV⟩
    rcases Y with ⟨⟨n, W⟩, hW⟩
    exact (hV.fromBlocks_zero hW).submatrix_equiv finSumFinEquiv.symm⟩

/-- Negation operation on `KnotSeifertPair`. -/
abbrev KnotSeifertPair.neg (X : KnotSeifertPair) : KnotSeifertPair :=
  ⟨TauCeti.KnotTheory.IntegralSquareMatrix.neg X.1, X.2.neg⟩

/-- Empty (`0 × 0`) `KnotSeifertPair` representing the unknot. -/
abbrev KnotSeifertPair.zero : KnotSeifertPair :=
  ⟨⟨0, 0⟩, TauCeti.KnotTheory.isKnotSeifertMatrix_of_isEmpty 0⟩

/-- Witt-stabilized algebraic concordance relation on `KnotSeifertPair`: `X` and `Y` are Witt
algebraically concordant if `X ⊕ S` is algebraically concordant to `Y` for some algebraically slice
knot Seifert matrix `S`. -/
abbrev WittAlgebraicallyConcordant (X Y : KnotSeifertPair) : Prop :=
  ∃ S : KnotSeifertPair,
    TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice S.1 ∧
    TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant
      (X.orthogonalSum S).1 Y.1

/-- `WittAlgebraicallyConcordant` is an equivalence relation on `KnotSeifertPair`. -/
theorem equivalence_wittAlgebraicallyConcordant : Equivalence WittAlgebraicallyConcordant where
  refl X := by
    have hZ : TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice
        KnotSeifertPair.zero.1 :=
      (TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty 0).isAlgebraicallySlice
    refine ⟨KnotSeifertPair.zero, hZ, ?_⟩
    exact (TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.refl X.1).of_sEquivalent
      (sEquivalent_orthogonalSum_zero X.1)
      (TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.refl X.1)
  symm {X Y} := by
    rintro ⟨S, hS, hXSY⟩
    refine ⟨S.neg, hS.neg, ?_⟩
    have hYXS := hXSY.symm
    have hneg_sum : TauCeti.KnotTheory.IntegralSquareMatrix.neg
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X.1 S.1) =
        TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X.neg.1 S.neg.1 := by
      rcases X with ⟨⟨m, V⟩, _⟩; rcases S with ⟨⟨k, U⟩, _⟩
      simp only [TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
        TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk, Sigma.mk.inj_iff, heq_eq_eq,
        true_and]
      rw [← Pi.neg_apply, ← Pi.neg_apply, ← Matrix.submatrix_neg, Matrix.fromBlocks_neg]
      simp only [neg_zero]
    rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff] at hYXS ⊢
    rw [hneg_sum] at hYXS
    have hseq := (sEquivalent_orthogonalSum_assoc Y.1 S.neg.1 X.neg.1).trans
      ((TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm
        S.neg.1 X.neg.1).orthogonalSum_right Y.1)
    exact hYXS.of_sEquivalent hseq
  trans {X Y Z} := by
    rintro ⟨S₁, hS₁, hXY⟩ ⟨S₂, hS₂, hYZ⟩
    let T : KnotSeifertPair :=
      ((Y.neg.orthogonalSum Y).orthogonalSum S₁).orthogonalSum S₂
    have hYY : TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice
        (Y.neg.orthogonalSum Y).1 := by
      have hrefl : TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice
          (Y.orthogonalSum Y.neg).1 :=
        TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.refl Y.1
      exact hrefl.of_sEquivalent
        (TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm Y.neg.1 Y.1)
    refine ⟨T, (hYY.orthogonalSum hS₁).orthogonalSum hS₂, ?_⟩
    rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff] at hXY hYZ ⊢
    have hsum := hXY.orthogonalSum hYZ
    let M_YZ := TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum Y.neg.1 (Y.orthogonalSum S₂).1
    have hs1 : TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
        T.1 (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum S₁.1 M_YZ) := by
      have a1 := TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm
        (Y.neg.orthogonalSum Y).1 S₁.1
      have a2 := a1.orthogonalSum_left S₂.1
      have a3 := sEquivalent_orthogonalSum_assoc S₁.1 (Y.neg.orthogonalSum Y).1 S₂.1
      have a4 := (sEquivalent_orthogonalSum_assoc Y.neg.1 Y.1 S₂.1).orthogonalSum_right S₁.1
      exact a2.trans (a3.trans a4)
    have hs2 : TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
        (X.orthogonalSum T).1
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
          (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum (X.orthogonalSum S₁).1 Y.neg.1)
          (Y.orthogonalSum S₂).1) := by
      have b1 := hs1.orthogonalSum_right X.1
      have b2 := (sEquivalent_orthogonalSum_assoc X.1 S₁.1 M_YZ).symm
      have b3 := (sEquivalent_orthogonalSum_assoc (X.orthogonalSum S₁).1 Y.neg.1
        (Y.orthogonalSum S₂).1).symm
      exact b1.trans (b2.trans b3)
    have hs3 : TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum (X.orthogonalSum T).1 Z.neg.1)
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
          (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum (X.orthogonalSum S₁).1 Y.neg.1)
          (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum (Y.orthogonalSum S₂).1 Z.neg.1)) :=
      (hs2.orthogonalSum_left Z.neg.1).trans
        (sEquivalent_orthogonalSum_assoc _ (Y.orthogonalSum S₂).1 Z.neg.1)
    exact hsum.of_sEquivalent hs3

/-- Setoid of Witt-stabilized algebraic concordance on `KnotSeifertPair`. -/
abbrev wittAlgebraicallyConcordantSetoid : Setoid KnotSeifertPair where
  r := WittAlgebraicallyConcordant
  iseqv := equivalence_wittAlgebraicallyConcordant

/-- **Levine's Algebraic Concordance Group $\mathcal{G}$**: abelian group of unimodular knot
Seifert matrices modulo Witt-stabilized algebraic concordance. -/
abbrev LevineConcordanceGroup : Type :=
  Quotient wittAlgebraicallyConcordantSetoid

/-- Quotient class `[X] ∈ LevineConcordanceGroup` of a `KnotSeifertPair`. -/
abbrev LevineConcordanceGroup.mk (X : KnotSeifertPair) : LevineConcordanceGroup :=
  Quotient.mk wittAlgebraicallyConcordantSetoid X

/-- Helper: S-equivalent `KnotSeifertPair`s determine equal classes in `LevineConcordanceGroup`. -/
private theorem levine_mk_eq_of_sEquivalent {X Y : KnotSeifertPair}
    (h : TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent X.1 Y.1) :
    LevineConcordanceGroup.mk X = LevineConcordanceGroup.mk Y := by
  apply Quotient.sound
  refine ⟨KnotSeifertPair.zero,
    (TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty 0).isAlgebraicallySlice, ?_⟩
  exact (TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.refl Y.1).of_sEquivalent
    ((sEquivalent_orthogonalSum_zero X.1).trans h)
    (TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.refl Y.1)

/-- Additive commutative group structure on `LevineConcordanceGroup`. -/
instance instAddCommGroupLevineConcordanceGroup : AddCommGroup LevineConcordanceGroup :=
  let zeroL : LevineConcordanceGroup := LevineConcordanceGroup.mk KnotSeifertPair.zero
  let negL : LevineConcordanceGroup → LevineConcordanceGroup :=
    Quotient.lift (fun X : KnotSeifertPair ↦ LevineConcordanceGroup.mk X.neg)
      fun X Y ⟨S, hS, hXSY⟩ ↦ by
        apply Quotient.sound
        refine ⟨S.neg, hS.neg, ?_⟩
        rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff] at hXSY ⊢
        have hneg := hXSY.neg
        have heq : TauCeti.KnotTheory.IntegralSquareMatrix.neg
            (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum (X.orthogonalSum S).1 Y.neg.1) =
            TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
              (X.neg.orthogonalSum S.neg).1 Y.neg.neg.1 := by
          rcases X with ⟨⟨m, V⟩, _⟩; rcases Y with ⟨⟨n, W⟩, _⟩; rcases S with ⟨⟨k, U⟩, _⟩
          simp only [TauCeti.KnotTheory.IntegralSquareMatrix.neg_mk,
            TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk, Sigma.mk.inj_iff, heq_eq_eq,
            true_and]
          rw [← Pi.neg_apply, ← Pi.neg_apply, ← Matrix.submatrix_neg, Matrix.fromBlocks_neg,
            ← Pi.neg_apply, ← Pi.neg_apply, ← Matrix.submatrix_neg, Matrix.fromBlocks_neg]
          simp only [neg_zero]
        exact heq ▸ hneg
  let addL : LevineConcordanceGroup → LevineConcordanceGroup → LevineConcordanceGroup :=
    Quotient.lift₂ (fun X Y : KnotSeifertPair ↦ LevineConcordanceGroup.mk (X.orthogonalSum Y))
      fun X₁ Y₁ X₂ Y₂ ⟨S₁, hS₁, h₁⟩ ⟨S₂, hS₂, h₂⟩ ↦ by
        apply Quotient.sound
        refine ⟨S₁.orthogonalSum S₂, hS₁.orthogonalSum hS₂, ?_⟩
        have hsum := h₁.orthogonalSum h₂
        have hs : TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
            ((X₁.orthogonalSum Y₁).orthogonalSum (S₁.orthogonalSum S₂)).1
            ((X₁.orthogonalSum S₁).orthogonalSum (Y₁.orthogonalSum S₂)).1 := by
          have a1 := sEquivalent_orthogonalSum_assoc X₁.1 Y₁.1 (S₁.orthogonalSum S₂).1
          have a2 := ((sEquivalent_orthogonalSum_assoc Y₁.1 S₁.1 S₂.1).symm.trans
            ((TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm Y₁.1 S₁.1
              ).orthogonalSum_left S₂.1)).orthogonalSum_right X₁.1
          have a3 := (sEquivalent_orthogonalSum_assoc S₁.1 Y₁.1 S₂.1).orthogonalSum_right X₁.1
          have a4 := (sEquivalent_orthogonalSum_assoc X₁.1 S₁.1 (Y₁.orthogonalSum S₂).1).symm
          exact a1.trans (a2.trans (a3.trans a4))
        exact hsum.of_sEquivalent hs
          (TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.refl _)
  { zero := zeroL
    neg := negL
    add := addL
    add_assoc := fun a b c ↦ by
      induction a using Quotient.inductionOn with | h X =>
      induction b using Quotient.inductionOn with | h Y =>
      induction c using Quotient.inductionOn with | h Z =>
      exact levine_mk_eq_of_sEquivalent (sEquivalent_orthogonalSum_assoc X.1 Y.1 Z.1)
    zero_add := fun a ↦ by
      induction a using Quotient.inductionOn with | h X =>
      exact levine_mk_eq_of_sEquivalent (sEquivalent_zero_orthogonalSum X.1)
    add_zero := fun a ↦ by
      induction a using Quotient.inductionOn with | h X =>
      exact levine_mk_eq_of_sEquivalent (sEquivalent_orthogonalSum_zero X.1)
    nsmul := @nsmulRec LevineConcordanceGroup ⟨zeroL⟩ ⟨addL⟩
    zsmul := @zsmulRec LevineConcordanceGroup ⟨zeroL⟩ ⟨addL⟩ ⟨negL⟩
      (@nsmulRec LevineConcordanceGroup ⟨zeroL⟩ ⟨addL⟩)
    neg_add_cancel := fun a ↦ by
      induction a using Quotient.inductionOn with | h X =>
      apply Quotient.sound
      refine ⟨KnotSeifertPair.zero,
        (TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty 0).isAlgebraicallySlice, ?_⟩
      rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff]
      have hrefl : TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice
          (X.orthogonalSum X.neg).1 :=
        TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.refl X.1
      have hYX := hrefl.of_sEquivalent
        (TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm X.neg.1 X.1)
      have hseq : TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
          (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
            ((X.neg.orthogonalSum X).orthogonalSum KnotSeifertPair.zero).1
            KnotSeifertPair.zero.neg.1)
          (X.neg.orthogonalSum X).1 := by
        have hz : KnotSeifertPair.zero.1.neg = ⟨0, 0⟩ := by simp
        change TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent
          (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
            ((X.neg.orthogonalSum X).orthogonalSum KnotSeifertPair.zero).1
            KnotSeifertPair.zero.1.neg) _
        rw [hz]
        exact (sEquivalent_orthogonalSum_zero _).trans (sEquivalent_orthogonalSum_zero _)
      exact hYX.of_sEquivalent hseq
    add_comm := fun a b ↦ by
      induction a using Quotient.inductionOn with | h X =>
      induction b using Quotient.inductionOn with | h Y =>
      exact levine_mk_eq_of_sEquivalent
        (TauCeti.KnotTheory.IntegralSquareMatrix.sEquivalent_orthogonalSum_comm X.1 Y.1) }

/-- Class `[X] = 0` in `LevineConcordanceGroup` iff `X` is stably algebraically slice. -/
theorem LevineConcordanceGroup.mk_eq_zero_iff (X : KnotSeifertPair) :
    LevineConcordanceGroup.mk X = 0 ↔
      ∃ S : KnotSeifertPair,
        TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice S.1 ∧
        TauCeti.KnotTheory.IntegralSquareMatrix.IsAlgebraicallySlice (X.orthogonalSum S).1 := by
  change Quotient.mk wittAlgebraicallyConcordantSetoid X =
      Quotient.mk wittAlgebraicallyConcordantSetoid KnotSeifertPair.zero ↔ _
  rw [Quotient.eq]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff]
  have hz : KnotSeifertPair.zero.1.neg = ⟨0, 0⟩ := by simp
  rw [hz]
  exact TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.isAlgebraicallySlice_iff
    (sEquivalent_orthogonalSum_zero (X.orthogonalSum S).1)

/-- Arf invariant homomorphism `LevineConcordanceGroup →+ ZMod 2`. -/
@[expose]
def levineArfHom : LevineConcordanceGroup →+ ZMod 2 where
  toFun := Quotient.lift (fun X : KnotSeifertPair ↦ TauCeti.KnotTheory.seifertArfInvariant X.1.2)
    fun X Y ⟨S, hS, hXSY⟩ ↦ by
      rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff] at hXSY
      have hdetX : ((X.1.2 - X.1.2ᵀ).det : ZMod 2) ≠ 0 := by
        rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp X.2]; simp
      have hdetS : ((S.1.2 - S.1.2ᵀ).det : ZMod 2) ≠ 0 := by
        rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp S.2]; simp
      have hdetXS : (((X.orthogonalSum S).1.2 - (X.orthogonalSum S).1.2ᵀ).det : ZMod 2) ≠ 0 := by
        rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp (X.orthogonalSum S).2]; simp
      have hdetY : ((Y.neg.1.2 - Y.neg.1.2ᵀ).det : ZMod 2) ≠ 0 := by
        rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp Y.neg.2]; simp
      have hS0 : TauCeti.KnotTheory.seifertArfInvariant S.1.2 = 0 :=
        hS.seifertArfInvariant_eq_zero
          ((TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp S.2)
      have hXSY0 : TauCeti.KnotTheory.seifertArfInvariant
          ((X.orthogonalSum S).orthogonalSum Y.neg).1.2 = 0 :=
        hXSY.seifertArfInvariant_eq_zero
          ((TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp
            ((X.orthogonalSum S).orthogonalSum Y.neg).2)
      have hadd1 : TauCeti.KnotTheory.seifertArfInvariant
          ((X.orthogonalSum S).orthogonalSum Y.neg).1.2 =
          TauCeti.KnotTheory.seifertArfInvariant (X.orthogonalSum S).1.2 +
            TauCeti.KnotTheory.seifertArfInvariant Y.1.2 := by
        rcases Y with ⟨⟨n, W⟩, hW⟩
        have hdetW : ((-W - (-W)ᵀ).det : ZMod 2) ≠ 0 := hdetY
        change TauCeti.KnotTheory.seifertArfInvariant
            (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
              (X.orthogonalSum S).1 ⟨n, -W⟩).2 =
          TauCeti.KnotTheory.seifertArfInvariant (X.orthogonalSum S).1.2 +
            TauCeti.KnotTheory.seifertArfInvariant W
        rw [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
          TauCeti.KnotTheory.seifertArfInvariant_submatrix_equiv]
        change TauCeti.KnotTheory.seifertArfInvariant
            (Matrix.fromBlocks (X.orthogonalSum S).1.2 0 0 (-W)) = _
        rw [TauCeti.KnotTheory.seifertArfInvariant_fromBlocks_zero hdetXS hdetW,
          TauCeti.KnotTheory.seifertArfInvariant_neg]
      have hadd2 : TauCeti.KnotTheory.seifertArfInvariant (X.orthogonalSum S).1.2 =
          TauCeti.KnotTheory.seifertArfInvariant X.1.2 +
            TauCeti.KnotTheory.seifertArfInvariant S.1.2 := by
        change TauCeti.KnotTheory.seifertArfInvariant
            (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X.1 S.1).2 = _
        rw [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
          TauCeti.KnotTheory.seifertArfInvariant_submatrix_equiv,
          TauCeti.KnotTheory.seifertArfInvariant_fromBlocks_zero hdetX hdetS]
      rw [hadd1, hadd2, hS0, add_zero] at hXSY0
      exact CharTwo.add_eq_zero.mp hXSY0
  map_zero' := by
    change TauCeti.KnotTheory.seifertArfInvariant (0 : Matrix (Fin 0) (Fin 0) ℤ) = 0
    exact TauCeti.KnotTheory.seifertArfInvariant_of_isEmpty (0 : Matrix (Fin 0) (Fin 0) ℤ)
  map_add' a b := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    have hdetX : ((X.1.2 - X.1.2ᵀ).det : ZMod 2) ≠ 0 := by
      rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp X.2]; simp
    have hdetY : ((Y.1.2 - Y.1.2ᵀ).det : ZMod 2) ≠ 0 := by
      rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp Y.2]; simp
    change TauCeti.KnotTheory.seifertArfInvariant
        (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X.1 Y.1).2 =
      TauCeti.KnotTheory.seifertArfInvariant X.1.2 +
        TauCeti.KnotTheory.seifertArfInvariant Y.1.2
    rw [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
      TauCeti.KnotTheory.seifertArfInvariant_submatrix_equiv,
      TauCeti.KnotTheory.seifertArfInvariant_fromBlocks_zero hdetX hdetY]

/-- Evaluating `levineArfHom` on `LevineConcordanceGroup.mk X` gives `seifertArfInvariant X.1.2`. -/
@[simp, grind =]
theorem levineArfHom_mk (X : KnotSeifertPair) :
    levineArfHom (LevineConcordanceGroup.mk X) =
      TauCeti.KnotTheory.seifertArfInvariant X.1.2 := rfl

/-- Classical knot signature homomorphism `LevineConcordanceGroup →+ ℤ` at $\omega = -1$. -/
@[expose]
def levineSignatureHom : LevineConcordanceGroup →+ ℤ where
  toFun := Quotient.lift (fun X : KnotSeifertPair ↦
      TauCeti.KnotTheory.tristramLevineSignature (X.1.2.map ((↑) : ℤ → ℝ)) (-1 : ℂ))
    fun X Y ⟨S, hS, hXSY⟩ ↦ by
      rw [TauCeti.KnotTheory.IntegralSquareMatrix.algebraicallyConcordant_iff] at hXSY
      have hp2 : Nat.Prime 2 := by decide
      have hω : ((-1 : Circle) ^ (2 ^ 1)) = 1 := by ext; simp
      have hcoe : ((-1 : Circle) : ℂ) = (-1 : ℂ) := by simp
      have hS0 : TauCeti.KnotTheory.tristramLevineSignature
          (S.1.2.map ((↑) : ℤ → ℝ)) ((-1 : Circle) : ℂ) = 0 :=
        hS.tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
          ((TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp S.2) hp2 hω
      have hXSY0 : TauCeti.KnotTheory.tristramLevineSignature
          (((X.orthogonalSum S).orthogonalSum Y.neg).1.2.map ((↑) : ℤ → ℝ))
          ((-1 : Circle) : ℂ) = 0 :=
        hXSY.tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
          ((TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp
            ((X.orthogonalSum S).orthogonalSum Y.neg).2) hp2 hω
      have hsumY : TauCeti.KnotTheory.tristramLevineSignature
          ((Y.orthogonalSum Y.neg).1.2.map ((↑) : ℤ → ℝ)) ((-1 : Circle) : ℂ) = 0 :=
        (TauCeti.KnotTheory.IntegralSquareMatrix.AlgebraicallyConcordant.refl Y.1
          ).tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
            ((TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp
              (Y.orthogonalSum Y.neg).2) hp2 hω
      rw [TauCeti.KnotTheory.IntegralSquareMatrix.tristramLevineSignature_orthogonalSum] at hsumY
      rw [TauCeti.KnotTheory.IntegralSquareMatrix.tristramLevineSignature_orthogonalSum,
        TauCeti.KnotTheory.IntegralSquareMatrix.tristramLevineSignature_orthogonalSum] at hXSY0
      rw [hcoe] at hS0 hXSY0 hsumY
      linarith
  map_zero' := by
    change TauCeti.KnotTheory.tristramLevineSignature
        ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℝ)) (-1 : ℂ) = 0
    have hp2 : Nat.Prime 2 := by decide
    have hω : ((-1 : Circle) ^ (2 ^ 1)) = 1 := by ext; simp
    have hcoe : ((-1 : Circle) : ℂ) = (-1 : ℂ) := by simp
    have h0 := ((TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty
        (0 : Matrix (Fin 0) (Fin 0) ℤ)).isAlgebraicallySlice
      ).tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
        ((TauCeti.KnotTheory.isKnotSeifertMatrix_int_iff_isUnit _).mp KnotSeifertPair.zero.2)
        hp2 hω
    rwa [hcoe] at h0
  map_add' a b := by
    induction a using Quotient.inductionOn with | h X =>
    induction b using Quotient.inductionOn with | h Y =>
    change TauCeti.KnotTheory.tristramLevineSignature
        ((TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum X.1 Y.1).2.map ((↑) : ℤ → ℝ))
          (-1 : ℂ) =
      TauCeti.KnotTheory.tristramLevineSignature (X.1.2.map ((↑) : ℤ → ℝ)) (-1 : ℂ) +
        TauCeti.KnotTheory.tristramLevineSignature (Y.1.2.map ((↑) : ℤ → ℝ)) (-1 : ℂ)
    exact TauCeti.KnotTheory.IntegralSquareMatrix.tristramLevineSignature_orthogonalSum X.1 Y.1
      (-1 : ℂ)

/-- Evaluating `levineSignatureHom` on `LevineConcordanceGroup.mk X` gives the Tristram–Levine
signature at `-1`. -/
@[simp, grind =]
theorem levineSignatureHom_mk (X : KnotSeifertPair) :
    levineSignatureHom (LevineConcordanceGroup.mk X) =
      TauCeti.KnotTheory.tristramLevineSignature (X.1.2.map ((↑) : ℤ → ℝ)) (-1 : ℂ) := rfl

/-- Canonical low-stage `CotSolvableFiltration` on `LevineConcordanceGroup`:
$\mathcal{F}_0 = \ker(\mathrm{Arf})$ and $\mathcal{F}_s = \{0\}$ for $s \ge 0.5$. -/
@[expose]
def levineCotFiltration : CotSolvableFiltration LevineConcordanceGroup where
  stage s := match s with
    | CotStage.whole 0 => levineArfHom.ker
    | _ => ⊥
  antitone' s t hst := by
    cases s with
    | whole n =>
        cases n with
        | zero =>
            cases t with
            | whole m =>
                cases m with
                | zero => exact le_rfl
                | succ _ => exact bot_le
            | half _ => exact bot_le
        | succ m =>
            have hlt : (CotStage.whole (m + 1)).toHalfSteps ≤ t.toHalfSteps := hst
            cases t with
            | whole k =>
                cases k with
                | zero => simp at hlt
                | succ _ => exact le_rfl
            | half _ => exact le_rfl
    | half n =>
        have hlt : (CotStage.half n).toHalfSteps ≤ t.toHalfSteps := hst
        cases t with
        | whole k =>
            cases k with
            | zero => simp at hlt
            | succ _ => exact le_rfl
        | half _ => exact le_rfl

/-- Stage `whole 0` of `levineCotFiltration` is `levineArfHom.ker`. -/
@[simp, grind =]
theorem levineCotFiltration_whole_zero :
    levineCotFiltration.wholeSubgroup 0 = levineArfHom.ker := by rfl

/-- Stage `half 0` of `levineCotFiltration` is `⊥`. -/
@[simp, grind =]
theorem levineCotFiltration_half_zero :
    levineCotFiltration.halfSubgroup 0 = ⊥ := by rfl

/-- Amphicheiral genus-one Seifert matrix `((2, 1), (0, -2))` (knot `8₃`) with `Arf = 0`,
`Δ(-1) = 17` (non-square, hence non-slice), and exact order `2` in `LevineConcordanceGroup`. -/
def amphicheiralEightThreeMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -2

/-- **Low-Stage Filtration Theorem (`cot_filtration_subgroups_low_stages`)**:
1. `levineArfHom` is surjective onto `ZMod 2`;
2. `[X] ∈ F_0` iff `seifertArfInvariant X = 0`;
3. `[X] ∈ F_{0.5}` iff `X` is stably algebraically slice (`[X] = 0`);
4. `F_0` contains an explicit element of exact order `2` (`[amphicheiralEightThreeMatrix]`). -/
theorem cot_filtration_subgroups_low_stages :
    Function.Surjective levineArfHom ∧
      (∀ X : KnotSeifertPair,
        LevineConcordanceGroup.mk X ∈ levineCotFiltration.wholeSubgroup 0 ↔
          TauCeti.KnotTheory.seifertArfInvariant X.1.2 = 0) ∧
      (∀ X : KnotSeifertPair,
        LevineConcordanceGroup.mk X ∈ levineCotFiltration.halfSubgroup 0 ↔
          LevineConcordanceGroup.mk X = 0) ∧
      (∃ g : LevineConcordanceGroup,
        g ∈ levineCotFiltration.wholeSubgroup 0 ∧ g ≠ 0 ∧ 2 • g = 0) := by
  refine ⟨fun z ↦ ?_, fun X ↦ ?_, fun X ↦ ?_, ?_⟩
  · fin_cases z
    · exact ⟨0, map_zero levineArfHom⟩
    · refine ⟨LevineConcordanceGroup.mk ⟨⟨2, TauCeti.KnotTheory.trefoilSeifertMatrix⟩,
        TauCeti.KnotTheory.isKnotSeifertMatrix_trefoilSeifertMatrix⟩, ?_⟩
      rw [levineArfHom_mk]
      exact TauCeti.KnotTheory.seifertArfInvariant_trefoilSeifertMatrix
  · simp
  · simp
  · have hV : TauCeti.KnotTheory.IsKnotSeifertMatrix amphicheiralEightThreeMatrix := by
      rw [TauCeti.KnotTheory.isKnotSeifertMatrix_iff, Matrix.det_fin_two]
      simp [amphicheiralEightThreeMatrix]
    let X₈ : KnotSeifertPair := ⟨⟨2, amphicheiralEightThreeMatrix⟩, hV⟩
    have heval : eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
        (TauCeti.KnotTheory.alexander amphicheiralEightThreeMatrix) = 17 := by
      rw [TauCeti.KnotTheory.alexander_fin_two]
      have hneg : ((-1 : ℤˣ) ^ (-1 : ℤ) : ℤˣ) = -1 := by ext; simp
      simp only [amphicheiralEightThreeMatrix, Matrix.of_apply, map_sub, map_add, map_mul,
        map_neg, map_one, map_ofNat, eval₂_T, zpow_one, hneg, Units.val_neg, Units.val_one]
      norm_num
    have harf0 : TauCeti.KnotTheory.seifertArfInvariant amphicheiralEightThreeMatrix = 0 := by
      rw [TauCeti.KnotTheory.seifertArfInvariant_eq_zero_iff_modEq_eight
        (TauCeti.KnotTheory.isKnotSeifertMatrix_iff.mp hV), heval]
      decide
    have hne0 : LevineConcordanceGroup.mk X₈ ≠ 0 := by
      intro h0
      obtain ⟨S, hS, hXS⟩ := (LevineConcordanceGroup.mk_eq_zero_iff X₈).mp h0
      have hsqS : IsSquare (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (TauCeti.KnotTheory.alexander S.1.2)) :=
        hS.isSquare_eval₂_neg_one_alexander
      have hsqXS : IsSquare (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (TauCeti.KnotTheory.alexander (X₈.orthogonalSum S).1.2)) :=
        hXS.isSquare_eval₂_neg_one_alexander
      have halexMul : eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
          (TauCeti.KnotTheory.alexander (X₈.orthogonalSum S).1.2) =
          17 * eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (TauCeti.KnotTheory.alexander S.1.2) := by
        rcases S with ⟨⟨k, U⟩, hU⟩
        obtain ⟨g, hg⟩ : Even k := by
          simpa [Fintype.card_fin] using hU.even_card
        have hk2g : k = 2 * g := by omega
        have hblock : TauCeti.KnotTheory.alexander
            (Matrix.fromBlocks amphicheiralEightThreeMatrix 0 0 U) =
            TauCeti.KnotTheory.alexander amphicheiralEightThreeMatrix *
              TauCeti.KnotTheory.alexander U := by
          have hc1 : Fintype.card (Fin 2) = 2 * 1 := rfl
          have hc2 : Fintype.card (Fin k) = 2 * g := by simpa using hk2g
          have hc3 : Fintype.card (Fin 2 ⊕ Fin k) = 2 * (1 + g) := by
            rw [Fintype.card_sum, hc1, hc2]; omega
          have hmat : TauCeti.KnotTheory.alexanderMatrix
              (Matrix.fromBlocks amphicheiralEightThreeMatrix 0 0 U) =
              Matrix.fromBlocks (TauCeti.KnotTheory.alexanderMatrix amphicheiralEightThreeMatrix)
                0 0 (TauCeti.KnotTheory.alexanderMatrix U) := by
            ext (i | i) (j | j) <;> simp [TauCeti.KnotTheory.alexanderMatrix_apply]
          rw [TauCeti.KnotTheory.alexander_eq_of_card _ hc3,
            TauCeti.KnotTheory.alexander_eq_of_card _ hc1,
            TauCeti.KnotTheory.alexander_eq_of_card _ hc2, hmat, Matrix.det_fromBlocks_zero₂₁]
          have hT : (T (-((1 + g : ℕ) : ℤ)) : ℤ[T;T⁻¹]) =
              T (-((1 : ℕ) : ℤ)) * T (-(g : ℤ)) := by
            rw [← T_add]; congr 1; omega
          rw [hT]; ring
        change eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
            (TauCeti.KnotTheory.alexander
              (TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum
                ⟨2, amphicheiralEightThreeMatrix⟩ ⟨k, U⟩).2) = _
        rw [TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum_mk,
          Matrix.alexander_submatrix_equiv_self, hblock, map_mul, heval]
      have hS1 : eval₂ (RingHom.id ℤ) (1 : ℤˣ) (TauCeti.KnotTheory.alexander S.1.2) = 1 :=
        S.2.eval₂_one_alexander
      have hS_ne : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (TauCeti.KnotTheory.alexander S.1.2) ≠ 0 := by
        intro hzero
        have hmod := TauCeti.KnotTheory.eval₂_neg_one_mod_two_eq_eval₂_one_mod_two
          (TauCeti.KnotTheory.alexander S.1.2)
        rw [hzero, hS1] at hmod
        norm_num at hmod
      obtain ⟨a, ha⟩ := hsqS
      obtain ⟨b, hb⟩ := hsqXS
      rw [halexMul, ha] at hb
      have ha_ne : a ≠ 0 := fun hzero ↦ hS_ne (by rw [ha, hzero, mul_zero])
      have hdvd17 : (17 : ℤ) ∣ b * b := ⟨a * a, by linarith⟩
      have hp17 : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      obtain ⟨c, rfl⟩ := hp17.dvd_of_dvd_pow (show (17 : ℤ) ∣ b ^ 2 by rwa [sq])
      have hdiv : 17 * (c * c) = a * a :=
        mul_left_cancel₀ (by norm_num : (17 : ℤ) ≠ 0) (by linarith)
      have hnat : 17 * (c.natAbs ^ 2) = a.natAbs ^ 2 := by
        have h1 := congrArg Int.natAbs hdiv
        simpa [Int.natAbs_mul, sq] using h1
      have hc_pos : 0 < c.natAbs := by
        by_contra hc0; simp only [not_lt, Nat.le_zero] at hc0
        rw [hc0] at hnat; simp at hnat
        have ha0 : a.natAbs = 0 := by nlinarith
        exact Int.natAbs_ne_zero.mpr ha_ne ha0
      have hval := congrArg (fun n : ℕ ↦ n.factorization 17) hnat
      rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hc_pos.ne'),
        Nat.factorization_pow, Nat.factorization_pow] at hval
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Nat.Prime.factorization_self (by decide : Nat.Prime 17)] at hval
      omega
    have hmem0 : LevineConcordanceGroup.mk X₈ ∈ levineCotFiltration.wholeSubgroup 0 := by
      simp [X₈, harf0]
    refine ⟨LevineConcordanceGroup.mk X₈, hmem0, hne0, ?_⟩
    rw [two_nsmul]
    have hsum_mk : LevineConcordanceGroup.mk X₈ + LevineConcordanceGroup.mk X₈ =
        LevineConcordanceGroup.mk (X₈.orthogonalSum X₈) := by rfl
    rw [hsum_mk, LevineConcordanceGroup.mk_eq_zero_iff]
    refine ⟨KnotSeifertPair.zero,
      (TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty
        (0 : Matrix (Fin 0) (Fin 0) ℤ)).isAlgebraicallySlice, ?_⟩
    -- `X₈ ⊕ X₈` is metabolic via unimodular basis `{(1, 1, 1, -1), (-4, -5, 0, 1)}`:
    have hmet4 : TauCeti.KnotTheory.IsMetabolicSeifertMatrix
        (Matrix.fromBlocks amphicheiralEightThreeMatrix 0 0 amphicheiralEightThreeMatrix) := by
      let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 := Equiv.refl _
      let P11 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![-4, -5]]
      let P12 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![0, 1]]
      let P4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := Matrix.fromBlocks P11 P12 0 1
      have hP4 : IsUnit P4.det := by
        have hd : P4.det = -1 := by
          rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_two]
          simp [P11]
        rw [hd]
        exact isUnit_one.neg
      refine ⟨2, e4, P4, hP4, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P4, P11, P12, e4, amphicheiralEightThreeMatrix, Matrix.toBlocks₁₁, Matrix.mul_apply,
          Fintype.sum_sum_type, Fin.sum_univ_two]
    exact ((hmet4.submatrix_equiv finSumFinEquiv.symm).isAlgebraicallySlice).orthogonalSum
      (TauCeti.KnotTheory.isMetabolicSeifertMatrix_of_isEmpty
        (0 : Matrix (Fin 0) (Fin 0) ℤ)).isAlgebraicallySlice

end LevineConcordanceGroup

/-! ### 4. Freedman Topological Sliceness and Hedden Whitehead Double Witness -/

section FreedmanAndHeddenPillars

/-- **Base-case theorem under standard Lean axioms**: the standard unknot `TauCeti.unknot` has
perfect commutator subgroup, is topologically slice, and has `τ = 0` on `GridDiagram.twoByTwo`. -/
theorem unknot_freedman_and_tau_base :
    TauCeti.unknot.HasPerfectCommutatorSubgroup ∧
      TauCeti.IsTopologicallySlice TauCeti.unknot ∧
      PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents
        TauCeti.GridDiagram.twoByTwo.isKnot_of_two TauCeti.unknot ∧
      TauCeti.GridDiagram.twoByTwo.isKnot_of_two.tau (ZMod 2) = 0 :=
  ⟨TauCeti.hasPerfectCommutatorSubgroup_unknot, TauCeti.isTopologicallySlice_unknot,
    PaperLib.KnotTheory.FloerHomology.presents_unknot_twoByTwo,
    PaperLib.KnotTheory.FloerHomology.SliceConcordance.GridDiagram.tau_twoByTwo (ZMod 2)⟩

/-- **Freedman's $\Delta_K(t) = 1$ Topological Sliceness Pillar** (M. H. Freedman, *The topology of
four-dimensional manifolds*, J. Differential Geom. 17 (1982), 357–453; M. H. Freedman and F. Quinn,
*Topology of 4-Manifolds*, Princeton Univ. Press, 1990, Theorem 11.7B): every smooth knot
`K : S¹ → S³` whose knot group has perfect commutator subgroup (`K.HasPerfectCommutatorSubgroup`,
equivalently Alexander polynomial $\Delta_K(t) = 1$) bounds a locally flat topological slice disk
in `D⁴` (`TauCeti.IsTopologicallySlice K`). -/
public megatheorem freedman_alexander_one_topologically_slice
    (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : K.HasPerfectCommutatorSubgroup) :
    TauCeti.IsTopologicallySlice K

/-- **Hedden's Positive Untwisted Whitehead Double of the Trefoil Pillar** (M. Hedden, *Knot Floer
homology of Whitehead doubles*, Geom. Topol. 11 (2007), 2277–2338,
`doi:10.2140/gt.2007.11.2277`, Theorem 1.4; grid-diagram realization and combinatorial `τ`
identification via C. Manolescu, P. Ozsváth, Z. Szabó, and D. Thurston, *On combinatorial link
Floer homology*, Geom. Topol. 11 (2007), 2339–2412, `doi:10.2140/gt.2007.11.2339`; Alexander
polynomial triviality via T. D. Cochran, K. E. Orr, and P. Teichner, *Knot concordance, Whitney
towers and $L^2$-signatures*, Ann. of Math. (2) 157 (2003), 433–519,
`doi:10.4007/annals.2003.157.433`): there exists a smooth knot `K : S¹ → S³` in connected-sum
position (realizing $\mathrm{Wh}_+(T_{2,3})$) presented by a knot grid diagram `G`
(`hG.Presents K`) with perfect commutator subgroup (`K.HasPerfectCommutatorSubgroup`,
$\Delta_K(t) = 1$) and grid concordance invariant `hG.tau (ZMod 2) = 1`. -/
public megatheorem hedden_whitehead_double_trefoil_tau :
    ∃ (m : ℕ) (G : TauCeti.GridDiagram m) (hG : G.IsKnot)
      (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      TauCeti.SmoothCircleEmbedding.IsConnectedSumPosition TauCeti.complexToEuclideanFour K ∧
        PaperLib.KnotTheory.FloerHomology.GridDiagram.IsKnot.Presents hG K ∧
        K.HasPerfectCommutatorSubgroup ∧ hG.tau (ZMod 2) = 1

/-- Discharges upstream `TauCeti.FreedmanSliceTheorem` directly from
`freedman_alexander_one_topologically_slice`. -/
@[megatheorem_corollary]
theorem freedmanSliceTheorem_holds : TauCeti.FreedmanSliceTheorem :=
  TauCeti.freedmanSliceTheorem_iff.mpr fun K hK ↦ freedman_alexander_one_topologically_slice K hK

/-- **Freedman Topological Sliceness and Low-Stage / Infinite-Order Concordance Summary**:
1. `TauCeti.FreedmanSliceTheorem` holds (`K.HasPerfectCommutatorSubgroup → IsTopologicallySlice K`);
2. Every knot with `K.HasPerfectCommutatorSubgroup` has topological slice genus `0` and trivial
   branched cover homology `BranchedCoverFirstHomology K x₀ r` for all `r : ℕ`;
3. `levineCotFiltration.wholeSubgroup 0` (`{Arf = 0}`) contains elements of infinite order
   (`[trefoil ⊕ trefoil]`) as well as exact order `2` in $\mathcal{F}_0 / \mathcal{F}_{0.5}$. -/
@[megatheorem_corollary]
theorem cot_infinite_quotients_and_freedman_slice :
    TauCeti.FreedmanSliceTheorem ∧
      (∀ (K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        K.HasPerfectCommutatorSubgroup →
          TauCeti.topologicalSliceGenus K = 0 ∧
            ∀ (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (r : ℕ),
              Subsingleton (BranchedCoverFirstHomology K x₀ r)) ∧
      (∃ g_inf g_tor : LevineConcordanceGroup,
        g_inf ∈ levineCotFiltration.wholeSubgroup 0 ∧
        (∀ k : ℕ, 0 < k → k • g_inf ≠ 0) ∧
        g_tor ∈ levineCotFiltration.wholeSubgroup 0 ∧ g_tor ≠ 0 ∧ 2 • g_tor = 0) := by
  refine ⟨freedmanSliceTheorem_holds, fun K hK ↦
    ⟨(freedman_alexander_one_topologically_slice K hK).topologicalSliceGenus_eq_zero,
      fun x₀ r ↦ subsingleton_branchedCoverFirstHomology_of_hasPerfectCommutatorSubgroup hK x₀ r⟩,
    ?_⟩
  obtain ⟨-, -, -, g_tor, htor0, htor_ne, htor2⟩ := cot_filtration_subgroups_low_stages
  let X₃ : KnotSeifertPair :=
    ⟨⟨2, TauCeti.KnotTheory.trefoilSeifertMatrix⟩,
      TauCeti.KnotTheory.isKnotSeifertMatrix_trefoilSeifertMatrix⟩
  let g_inf : LevineConcordanceGroup := LevineConcordanceGroup.mk (X₃.orthogonalSum X₃)
  have hsum_mk : g_inf = LevineConcordanceGroup.mk X₃ + LevineConcordanceGroup.mk X₃ := by rfl
  have hinf_arf : g_inf ∈ levineCotFiltration.wholeSubgroup 0 := by
    rw [levineCotFiltration_whole_zero, AddMonoidHom.mem_ker, hsum_mk, map_add, levineArfHom_mk,
      TauCeti.KnotTheory.seifertArfInvariant_trefoilSeifertMatrix]
    decide
  have hsig_ne : levineSignatureHom (LevineConcordanceGroup.mk X₃) ≠ 0 := by
    rw [levineSignatureHom_mk, TauCeti.KnotTheory.tristramLevineSignature_neg_one,
      TauCeti.KnotTheory.signature_trefoilSeifertMatrix]
    decide
  refine ⟨g_inf, g_tor, hinf_arf, fun k hk hkz ↦ ?_, htor0, htor_ne, htor2⟩
  have hksig := congrArg levineSignatureHom hkz
  rw [map_nsmul, map_zero] at hksig
  have h2sig :
      levineSignatureHom g_inf = 2 * levineSignatureHom (LevineConcordanceGroup.mk X₃) := by
    rw [hsum_mk, map_add, two_mul]
  rw [h2sig, nsmul_eq_mul] at hksig
  rcases mul_eq_zero.mp hksig with hk0 | h20
  · omega
  · exact hsig_ne (mul_eq_zero.mp h20 |>.resolve_left (by norm_num))

/-- **Topologically Slice, Smoothly Non-Slice Separation ($\mathrm{Wh}_+(T_{2,3})$)**:
there exists a smooth knot `K : S¹ → S³` ($\mathrm{Wh}_+(T_{2,3})$) that has perfect commutator
subgroup ($\Delta_K(t) = 1$), is topologically locally flat slice (`topologicalSliceGenus K = 0`)
with trivial cyclic branched cover homology at every degree `r`, yet satisfies `1 ≤ sliceGenus K`
and `¬ IsSmoothlySlice K`. -/
@[megatheorem_corollary]
theorem exists_perfectCommutator_topologicallySlice_not_smoothlySlice :
    ∃ K : TauCeti.SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      K.HasPerfectCommutatorSubgroup ∧
        TauCeti.IsTopologicallySlice K ∧
        TauCeti.topologicalSliceGenus K = 0 ∧
        (∀ (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (r : ℕ),
          Subsingleton (BranchedCoverFirstHomology K x₀ r)) ∧
        (1 : ℕ∞) ≤ TauCeti.sliceGenus K ∧
        ¬ TauCeti.IsSmoothlySlice K := by
  obtain ⟨m, G, hG, K, -, hGK, hPerf, hTau⟩ := hedden_whitehead_double_trefoil_tau
  have hTop : TauCeti.IsTopologicallySlice K := freedman_alexander_one_topologically_slice K hPerf
  have hBound :=
    PaperLib.KnotTheory.FloerHomology.SliceConcordance.ozsvathSzabo_tau_sliceGenus_bound
      hG (ZMod 2) K hGK
  rw [hTau] at hBound
  have hGe1 : (1 : ℕ∞) ≤ TauCeti.sliceGenus K := by simpa using hBound
  refine ⟨K, hPerf, hTop, hTop.topologicalSliceGenus_eq_zero,
    fun x₀ r ↦ subsingleton_branchedCoverFirstHomology_of_hasPerfectCommutatorSubgroup hPerf x₀ r,
    hGe1, fun hSm ↦ ?_⟩
  rw [hSm.sliceGenus_eq_zero] at hGe1
  exact absurd hGe1 (by decide)

end FreedmanAndHeddenPillars

end PaperLib.KnotTheory.Slice
