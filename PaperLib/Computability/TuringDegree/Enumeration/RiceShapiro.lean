module

public import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.RE

/-!
# Domain Index Sets, Rice's Theorem, and the Rice--Shapiro Theorem

Domain index sets $I(\mathcal{A}) = \{e \in \mathbb{N} \mid W_e \in \mathcal{A}\}$ under the
canonical computably enumerable numbering $W_e$, upward monotonicity and finite-subset compactness
of computably enumerable index sets, the full Rice--Shapiro criterion via computably enumerable
families of binary finite-set codes, Rice's theorem for domain index sets, and sharp enumerability
and non-enumerability classifications for finite-superset, nonemptiness, emptiness, totality,
co-totality, infinitude, and finiteness index sets.

## Main declarations

- `PaperLib.Enumeration.ceIndexSet`, `PaperLib.Enumeration.ceIndexSet_def`,
  `PaperLib.Enumeration.mem_ceIndexSet`, `PaperLib.Enumeration.ceIndexSet_empty`,
  `PaperLib.Enumeration.ceIndexSet_univ`, `PaperLib.Enumeration.ceIndexSet_compl`: domain index
  sets of families of subsets of $\mathbb{N}$.
- `PaperLib.Enumeration.mem_of_rePred_ceIndexSet_of_subset`,
  `PaperLib.Enumeration.exists_finset_subset_of_rePred_ceIndexSet`,
  `PaperLib.Enumeration.mem_iff_exists_finset_of_rePred_ceIndexSet`: Rice--Shapiro upward
  monotonicity and finite-subset compactness on c.e. sets.
- `PaperLib.Enumeration.rePred_ceIndexSet_iff`,
  `PaperLib.Enumeration.computablePred_ceIndexSet_iff`: the full Rice--Shapiro characterization
  and Rice's theorem for domain index sets.
- `PaperLib.Enumeration.rePred_ceIndexSet_superset_finset`,
  `PaperLib.Enumeration.rePred_ceIndexSet_nonempty`,
  `PaperLib.Enumeration.not_computablePred_ceIndexSet_nonempty`,
  `PaperLib.Enumeration.not_rePred_ceIndexSet_eq_empty`,
  `PaperLib.Enumeration.not_rePred_ceIndexSet_eq_univ`,
  `PaperLib.Enumeration.not_rePred_ceIndexSet_ne_univ`,
  `PaperLib.Enumeration.not_rePred_ceIndexSet_infinite`,
  `PaperLib.Enumeration.not_rePred_ceIndexSet_finite`: concrete c.e. and non-c.e. index-set
  classifications.
-/

public section

open Encodable Denumerable Nat.Partrec

namespace PaperLib.Enumeration

open TauCeti.Enumeration

/-! ### Domain index sets -/

/-- Domain index set `I(𝒜) = {e ∈ ℕ | W_e ∈ 𝒜}` of a family `𝒜 : Set (Set ℕ)` under the canonical
numbering `ceSet`. -/
def ceIndexSet (𝒜 : Set (Set ℕ)) : Set ℕ :=
  {e | ceSet e ∈ 𝒜}

/-- Definitional unfolding of `PaperLib.Enumeration.ceIndexSet`. -/
theorem ceIndexSet_def (𝒜 : Set (Set ℕ)) : ceIndexSet 𝒜 = {e | ceSet e ∈ 𝒜} :=
  (rfl)

/-- An index `e` lies in `ceIndexSet 𝒜` if and only if `ceSet e ∈ 𝒜`. -/
@[simp, grind =]
theorem mem_ceIndexSet {𝒜 : Set (Set ℕ)} {e : ℕ} : e ∈ ceIndexSet 𝒜 ↔ ceSet e ∈ 𝒜 :=
  Iff.rfl

/-- The domain index set of the empty family is empty. -/
@[simp, grind =]
theorem ceIndexSet_empty : ceIndexSet ∅ = ∅ := by
  ext e
  simp

/-- The domain index set of the universal family is `Set.univ`. -/
@[simp, grind =]
theorem ceIndexSet_univ : ceIndexSet Set.univ = Set.univ := by
  ext e
  simp

/-- Taking complements commutes with `ceIndexSet`. -/
theorem ceIndexSet_compl (𝒜 : Set (Set ℕ)) : ceIndexSet 𝒜ᶜ = (ceIndexSet 𝒜)ᶜ := by
  ext e
  simp

private lemma exists_computable_index_map {P : ℕ × ℕ → Prop} (hP : REPred P) :
    ∃ h : ℕ → ℕ, Computable h ∧ ∀ z x, x ∈ ceSet (h z) ↔ P (z, x) := by
  have hP' : REPred fun n : ℕ ↦ P n.unpair :=
    REPred.preimage Computable.unpair hP
  have hf : Nat.Partrec fun n : ℕ ↦
      (Part.assert (P n.unpair) fun _ ↦ Part.some ()).map fun _ ↦ 0 :=
    Partrec.nat_iff.mp (hP'.map (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  let h : ℕ → ℕ := fun z ↦ encode (c.curry z)
  have hh : Computable h :=
    (Primrec.encode.comp
      (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp
  refine ⟨h, hh, fun z x ↦ ?_⟩
  rw [show ceSet (h z) = (c.curry z).domSet from ceSet_encode (c.curry z)]
  rw [Code.mem_domSet, Encodable.encode_nat, Code.eval_curry, hc]
  simp [Part.assert]

/-! ### Rice--Shapiro upward monotonicity and finite-subset compactness -/

/-- Upward monotonicity of computably enumerable index sets on c.e. sets: if `ceIndexSet 𝒜` is
c.e., `U` and `V` are c.e. with `U ⊆ V`, and `U ∈ 𝒜`, then `V ∈ 𝒜`. -/
theorem mem_of_rePred_ceIndexSet_of_subset {𝒜 : Set (Set ℕ)} (hI : REPred (· ∈ ceIndexSet 𝒜))
    {U V : Set ℕ} (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) (hUV : U ⊆ V) (hU𝒜 : U ∈ 𝒜) :
    V ∈ 𝒜 := by
  by_contra hV𝒜
  have hrel : REPred fun p : ℕ × ℕ ↦ p.2 ∈ U ∨ (p.1 ∈ Nat.Partrec.diagonalHaltingSet ∧ p.2 ∈ V) :=
    (REPred.preimage Computable.snd hU).or
      ((REPred.preimage Computable.fst Nat.Partrec.rePred_mem_diagonalHaltingSet).and
        (REPred.preimage Computable.snd hV))
  obtain ⟨h, hh, hspec⟩ := exists_computable_index_map hrel
  refine Nat.Partrec.not_rePred_compl_diagonalHaltingSet
    ((REPred.preimage hh hI).of_eq fun z ↦ ?_)
  rw [mem_ceIndexSet, Set.mem_compl_iff]
  by_cases hz : z ∈ Nat.Partrec.diagonalHaltingSet
  · have heq : ceSet (h z) = V := by
      ext x
      rw [hspec z x]
      exact ⟨fun hx ↦ hx.elim (fun hu ↦ hUV hu) And.right, fun hv ↦ Or.inr ⟨hz, hv⟩⟩
    rw [heq]
    exact iff_of_false hV𝒜 (not_not.mpr hz)
  · have heq : ceSet (h z) = U := by
      ext x
      rw [hspec z x]
      simp [hz]
    rw [heq]
    exact iff_of_true hU𝒜 hz

/-- Finite-subset compactness of computably enumerable index sets: if `ceIndexSet 𝒜` is c.e. and
`W` is a c.e. set belonging to `𝒜`, then some finite subset `F ⊆ W` belongs to `𝒜`. -/
theorem exists_finset_subset_of_rePred_ceIndexSet {𝒜 : Set (Set ℕ)}
    (hI : REPred (· ∈ ceIndexSet 𝒜)) {W : Set ℕ} (hW : REPred (· ∈ W)) (hW𝒜 : W ∈ 𝒜) :
    ∃ F : Finset ℕ, (F : Set ℕ) ⊆ W ∧ (F : Set ℕ) ∈ 𝒜 := by
  by_contra! hno
  obtain ⟨e₀, he₀⟩ := rePred_iff_exists_ceSet_eq.mp hW
  let c₀ : Code := ofNat Code e₀
  have hc₀_lim : stageLimit c₀.domStage = W := by
    rw [PaperLib.Nat.Partrec.Code.stageLimit_domStage_eq_domSet c₀]
    ext x
    rw [Code.mem_domSet, Encodable.encode_nat, ← mem_ceSet, he₀]
  have hmat : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
      q.1.2 ∈ c₀.domStage q.2 ∧ ¬ q.1.1 ∈ (ofNat Code q.1.1).domStage q.2 := by
    have hleft : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 ∈ c₀.domStage q.2 :=
      (Code.primrecRel_mem_domStage.comp
        ((Primrec.const c₀).pair Primrec.snd)
        (Primrec.snd.comp Primrec.fst)).computablePred
    have hright : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
        q.1.1 ∈ (ofNat Code q.1.1).domStage q.2 :=
      (Code.primrecRel_mem_domStage_ofNat.comp
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).computablePred
    exact hleft.and hright.not
  have hrel : REPred fun p : ℕ × ℕ ↦
      ∃ s : ℕ, p.2 ∈ c₀.domStage s ∧ p.1 ∉ (ofNat Code p.1).domStage s :=
    ComputablePred.rePred_exists
      (p := fun (p : ℕ × ℕ) (s : ℕ) ↦
        p.2 ∈ c₀.domStage s ∧ p.1 ∉ (ofNat Code p.1).domStage s) hmat
  obtain ⟨g, hg, gspec⟩ := exists_computable_index_map hrel
  refine Nat.Partrec.not_rePred_compl_diagonalHaltingSet
    ((REPred.preimage hg hI).of_eq fun z ↦ ?_)
  rw [mem_ceIndexSet, Set.mem_compl_iff]
  by_cases hz : z ∈ Nat.Partrec.diagonalHaltingSet
  · have hdom : ((ofNat Code z).eval z).Dom := Nat.Partrec.mem_diagonalHaltingSet.mp hz
    obtain ⟨s₀, hs₀⟩ := Code.exists_mem_domStage_iff.mpr hdom
    have hsub_stage : ceSet (g z) ⊆ (c₀.domStage s₀ : Set ℕ) := by
      intro x hx
      obtain ⟨s, hxs, hzs⟩ := (gspec z x).mp hx
      have hlt : s < s₀ := not_le.mp fun hle ↦ hzs ((ofNat Code z).monotone_domStage hle hs₀)
      exact c₀.monotone_domStage hlt.le hxs
    have hfin : (ceSet (g z)).Finite := (c₀.domStage s₀).finite_toSet.subset hsub_stage
    have hsubW : ceSet (g z) ⊆ W := by
      refine hsub_stage.trans ?_
      rw [← hc₀_lim]
      exact subset_stageLimit c₀.domStage s₀
    have hnotA : ceSet (g z) ∉ 𝒜 := by
      have hcoe : ((hfin.toFinset : Finset ℕ) : Set ℕ) = ceSet (g z) := Set.Finite.coe_toFinset hfin
      rw [← hcoe]
      exact hno hfin.toFinset (hcoe.symm ▸ hsubW)
    exact iff_of_false hnotA (not_not.mpr hz)
  · have hall : ∀ s : ℕ, z ∉ (ofNat Code z).domStage s := fun s hzs ↦
      hz (Nat.Partrec.mem_diagonalHaltingSet.mpr
        (Code.exists_mem_domStage_iff.mp ⟨s, hzs⟩))
    have heq : ceSet (g z) = W := by
      rw [← hc₀_lim]
      ext x
      rw [gspec z x, mem_stageLimit]
      exact ⟨fun ⟨s, hxs, _⟩ ↦ ⟨s, hxs⟩, fun ⟨s, hxs⟩ ↦ ⟨s, hxs, hall s⟩⟩
    rw [heq]
    exact iff_of_true hW𝒜 hz

/-- Rice--Shapiro finite-subset characterization on c.e. sets: when `ceIndexSet 𝒜` is c.e., a c.e.
set `W` belongs to `𝒜` if and only if `W` contains a finite set in `𝒜`. -/
theorem mem_iff_exists_finset_of_rePred_ceIndexSet {𝒜 : Set (Set ℕ)}
    (hI : REPred (· ∈ ceIndexSet 𝒜)) {W : Set ℕ} (hW : REPred (· ∈ W)) :
    W ∈ 𝒜 ↔ ∃ F : Finset ℕ, (F : Set ℕ) ⊆ W ∧ (F : Set ℕ) ∈ 𝒜 :=
  ⟨exists_finset_subset_of_rePred_ceIndexSet hI hW, fun ⟨F, hFW, hF𝒜⟩ ↦
    mem_of_rePred_ceIndexSet_of_subset hI (REPred.finite F.finite_toSet) hW hFW hF𝒜⟩

/-! ### Full Rice--Shapiro criterion and Rice's theorem -/

/-- Full Rice--Shapiro theorem: `ceIndexSet 𝒜` is computably enumerable if and only if there exists
a computably enumerable set `E ⊆ ℕ` of binary finite-set codes such that `ceSet e ∈ 𝒜` holds
precisely when `(Finset.equivBitIndices u : Set ℕ) ⊆ ceSet e` for some `u ∈ E`. -/
theorem rePred_ceIndexSet_iff {𝒜 : Set (Set ℕ)} :
    REPred (· ∈ ceIndexSet 𝒜) ↔
      ∃ E : Set ℕ, REPred (· ∈ E) ∧
        ∀ e, ceSet e ∈ 𝒜 ↔ ∃ u ∈ E, (Finset.equivBitIndices u : Set ℕ) ⊆ ceSet e := by
  constructor
  · intro hI
    let η : ℕ → ℕ := fun u ↦ encode (PaperLib.Nat.Partrec.Code.finsetDomCode u)
    have hη : Computable η :=
      Computable.encode.comp PaperLib.Nat.Partrec.Code.computable_finsetDomCode
    let E : Set ℕ := {u | (Finset.equivBitIndices u : Set ℕ) ∈ 𝒜}
    have hE : REPred (· ∈ E) := by
      refine (REPred.preimage hη hI).of_eq fun u ↦ ?_
      simp [η, E]
    refine ⟨E, hE, fun e ↦ ?_⟩
    rw [mem_iff_exists_finset_of_rePred_ceIndexSet hI (rePred_mem_ceSet e)]
    constructor
    · rintro ⟨F, hFsub, hF𝒜⟩
      refine ⟨Finset.equivBitIndices.symm F, ?_, ?_⟩
      · simpa [E] using hF𝒜
      · simpa using hFsub
    · rintro ⟨u, huE, husub⟩
      exact ⟨Finset.equivBitIndices u, husub, huE⟩
  · rintro ⟨E, hE, hchar⟩
    have hsub : REPred fun p : ℕ × ℕ ↦ (Finset.equivBitIndices p.2 : Set ℕ) ⊆ ceSet p.1 := by
      have hl : Computable fun p : ℕ × ℕ ↦ p.2.bitIndices :=
        Primrec.nat_bitIndices.to_comp.comp Computable.snd
      have hR : REPred fun q : (ℕ × ℕ) × ℕ ↦ q.2 ∈ ceSet q.1.1 :=
        REPred.preimage ((Computable.fst.comp Computable.fst).pair Computable.snd)
          rePred_mem_ceSet_prod
      refine (REPred.forall_mem_list hl hR).of_eq fun ⟨e, u⟩ ↦ ?_
      simp [Set.subset_def, Finset.equivBitIndices_apply]
    have hpair : REPred fun p : ℕ × ℕ ↦
        p.2 ∈ E ∧ (Finset.equivBitIndices p.2 : Set ℕ) ⊆ ceSet p.1 :=
      (REPred.preimage Computable.snd hE).and hsub
    exact (REPred.exists_primcodable hpair).of_eq fun e ↦ (hchar e).symm

/-- Rice's theorem for domain index sets: `ceIndexSet 𝒜` is computable if and only if
`ceIndexSet 𝒜 = ∅` or `ceIndexSet 𝒜 = Set.univ`. -/
theorem computablePred_ceIndexSet_iff {𝒜 : Set (Set ℕ)} :
    ComputablePred (· ∈ ceIndexSet 𝒜) ↔
      ceIndexSet 𝒜 = ∅ ∨ ceIndexSet 𝒜 = Set.univ := by
  constructor
  · intro hcomp
    have hI : REPred (· ∈ ceIndexSet 𝒜) := hcomp.to_re
    have hIc : REPred (· ∈ ceIndexSet 𝒜ᶜ) := by
      rw [ceIndexSet_compl]
      exact hcomp.not.to_re
    rw [or_iff_not_imp_left]
    intro hne
    obtain ⟨e₁, he₁⟩ := Set.nonempty_iff_ne_empty.mpr hne
    ext e₂
    simp only [Set.mem_univ, iff_true, mem_ceIndexSet]
    by_contra he₂
    by_cases hempty : (∅ : Set ℕ) ∈ 𝒜
    · exact he₂ (mem_of_rePred_ceIndexSet_of_subset hI REPred.empty (rePred_mem_ceSet e₂)
        (Set.empty_subset _) hempty)
    · have he₁not : ceSet e₁ ∈ 𝒜ᶜ :=
        mem_of_rePred_ceIndexSet_of_subset hIc REPred.empty (rePred_mem_ceSet e₁)
          (Set.empty_subset _) hempty
      exact he₁not he₁
  · rintro (h | h) <;> rw [h]
    · exact ComputablePred.empty
    · exact ComputablePred.univ

/-! ### Index-set classifications and non-vacuity witnesses -/

/-- For every finite set `F : Finset ℕ`, the superset index set `{e | (F : Set ℕ) ⊆ ceSet e}` is
computably enumerable. -/
theorem rePred_ceIndexSet_superset_finset (F : Finset ℕ) :
    REPred (· ∈ ceIndexSet {W | (F : Set ℕ) ⊆ W}) := by
  refine rePred_ceIndexSet_iff.mpr
    ⟨{Finset.equivBitIndices.symm F}, REPred.finite (Set.finite_singleton _), fun e ↦ ?_⟩
  simp

/-- The nonemptiness index set `{e | (ceSet e).Nonempty}` is computably enumerable. -/
theorem rePred_ceIndexSet_nonempty : REPred (· ∈ ceIndexSet {W | W.Nonempty}) := by
  have hE : REPred (· ∈ ({u : ℕ | u ≠ 0} : Set ℕ)) :=
    ((Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred.not).to_re
  refine rePred_ceIndexSet_iff.mpr ⟨{u : ℕ | u ≠ 0}, hE, fun e ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨Finset.equivBitIndices.symm {x}, ?_, ?_⟩
    · intro h0
      have : ({x} : Finset ℕ) = ∅ := by
        simpa using congrArg Finset.equivBitIndices h0
      exact Finset.singleton_ne_empty x this
    · simpa using hx
  · rintro ⟨u, hu0, husub⟩
    have hne : (Finset.equivBitIndices u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hu0
      simpa using congrArg Finset.equivBitIndices.symm hemp
    exact hne.to_set.mono husub

/-- The nonemptiness index set `{e | (ceSet e).Nonempty}` is not computable. -/
theorem not_computablePred_ceIndexSet_nonempty :
    ¬ ComputablePred (· ∈ ceIndexSet {W | W.Nonempty}) := by
  intro hcomp
  rcases computablePred_ceIndexSet_iff.mp hcomp with hemp | huniv
  · obtain ⟨e, he⟩ := rePred_iff_exists_ceSet_eq.mp (REPred.univ (α := ℕ))
    have hmem : e ∈ ceIndexSet {W | W.Nonempty} := by
      simp [he]
    rw [hemp] at hmem
    exact hmem
  · obtain ⟨e, he⟩ := rePred_iff_exists_ceSet_eq.mp (REPred.empty (α := ℕ))
    have hmem : e ∈ ceIndexSet {W | W.Nonempty} := by
      rw [huniv]
      trivial
    simp [he] at hmem

/-- The emptiness index set `{e | ceSet e = ∅}` is not computably enumerable. -/
theorem not_rePred_ceIndexSet_eq_empty : ¬ REPred (· ∈ ceIndexSet {W | W = ∅}) := by
  intro hemp
  refine not_computablePred_ceIndexSet_nonempty
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨rePred_ceIndexSet_nonempty, ?_⟩)
  refine hemp.of_eq fun e ↦ ?_
  simp [Set.not_nonempty_iff_eq_empty]

/-- The totality index set `{e | ceSet e = Set.univ}` is not computably enumerable. -/
theorem not_rePred_ceIndexSet_eq_univ : ¬ REPred (· ∈ ceIndexSet {W | W = Set.univ}) := by
  intro htot
  obtain ⟨F, _, hF⟩ :=
    exists_finset_subset_of_rePred_ceIndexSet htot REPred.univ (rfl : (Set.univ : Set ℕ) = Set.univ)
  have hfin : (Set.univ : Set ℕ).Finite := hF ▸ F.finite_toSet
  exact Set.infinite_univ hfin

/-- The co-totality index set `{e | ceSet e ≠ Set.univ}` is not computably enumerable. -/
theorem not_rePred_ceIndexSet_ne_univ : ¬ REPred (· ∈ ceIndexSet {W | W ≠ Set.univ}) := by
  intro hne
  have hemp_ne : (∅ : Set ℕ) ≠ Set.univ := Set.empty_ne_univ
  exact mem_of_rePred_ceIndexSet_of_subset hne REPred.empty REPred.univ
    (Set.empty_subset _) hemp_ne rfl

/-- The infinitude index set `{e | (ceSet e).Infinite}` is not computably enumerable. -/
theorem not_rePred_ceIndexSet_infinite : ¬ REPred (· ∈ ceIndexSet {W | W.Infinite}) := by
  intro hinf
  obtain ⟨F, _, hF⟩ :=
    exists_finset_subset_of_rePred_ceIndexSet hinf REPred.univ Set.infinite_univ
  exact hF F.finite_toSet

/-- The finiteness index set `{e | (ceSet e).Finite}` is not computably enumerable. -/
theorem not_rePred_ceIndexSet_finite : ¬ REPred (· ∈ ceIndexSet {W | W.Finite}) := by
  intro hfin
  exact Set.infinite_univ (mem_of_rePred_ceIndexSet_of_subset hfin REPred.empty REPred.univ
    (Set.empty_subset _) Set.finite_empty)

end PaperLib.Enumeration
