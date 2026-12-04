module

public import PaperLib.Combinatorics.KeyPolynomial.KohnertThread

/-!
# Assaf--Searles Combinatorial Bijection and Quasi-Key Expansion

This module completes the Assaf--Searles combinatorial bijection between Kohnert diagrams and
quasi-key tableaux over `qlswap α`, proving the quasi-key expansion of Kohnert polynomials:
$$
\mathfrak{K}_\alpha(x_0, \dots, x_{n-1}) =
  \sum_{\beta \in \mathrm{qlswap}(\alpha)} \mathcal{Q}_\beta(x_0, \dots, x_{n-1})
$$
over every commutative semiring `R` and every weak composition `α : Fin n → ℕ`.

## Main declarations

- `KeyPolynomial.reconstructShape`, `KeyPolynomial.reconstructFilling`: the inverse map sending
  every Kohnert diagram `D ∈ kohnertDiagrams α` to its unique quasi-left-swap shape
  `β ∈ qlswap α` and reconstructed skyline filling of shape `β`.
- `KeyPolynomial.isQuasiKeyTableau_reconstructFilling`: proof that the reconstructed filling
  satisfies all four Assaf--Searles axioms `(QK1)`--`(QK4)`.
- `KeyPolynomial.diagramOfTableau_reconstructFilling`,
  `KeyPolynomial.reconstructShape_diagramOfTableau`,
  `KeyPolynomial.reconstructFilling_diagramOfTableau`: two-sided inverse proofs between
  `diagramOfTableau` and `(reconstructShape, reconstructFilling)`.
- `KeyPolynomial.kohnertDiagramsEquivQuasiKeyTableaux`,
  `KeyPolynomial.diagramRowWeight_kohnertDiagramsEquivQuasiKeyTableaux`: explicit weight-preserving
  equivalence between Kohnert diagrams of `α` and quasi-key tableaux over `qlswap α`.
- `KeyPolynomial.kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial`,
  `KeyPolynomial.card_kohnertDiagrams_eq_sum_qlswap_card_quasiKeyTableaux`: the polynomial
  expansion and cardinality identity.
- Concrete witnesses on `![0, 2, 1]`, `![0, 1]`, and `![1, 2]`.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Reconstruction of Quasi-Key Shape and Tableau from a Kohnert Diagram -/

section Reconstruction

variable {n : ℕ}

/-- The unique quasi-left-swap shape `β ∈ qlswap α` associated to a Kohnert diagram
`D ∈ kohnertDiagrams α`, obtained as the dominance-minimal representative in `lswap α` with the
same flattening as `threadLenAt D (Finset.univ.sup α) 0`. -/
noncomputable def reconstructShape {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) : Fin n → ℕ :=
  (exists_mem_qlswap_of_mem_lswap (threadLenAt_mem_lswap hD)).choose

/-- Membership of `reconstructShape hD` in `qlswap α`. -/
theorem reconstructShape_mem_qlswap {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    reconstructShape hD ∈ qlswap α :=
  (exists_mem_qlswap_of_mem_lswap (threadLenAt_mem_lswap hD)).choose_spec.1

/-- `reconstructShape hD` has the same flattening as `threadLenAt D (Finset.univ.sup α) 0`. -/
theorem flat_reconstructShape {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    flat (reconstructShape hD) = flat (threadLenAt D (Finset.univ.sup α) 0) :=
  (exists_mem_qlswap_of_mem_lswap (threadLenAt_mem_lswap hD)).choose_spec.2.1

/-- `threadLenAt D (Finset.univ.sup α) 0` dominates `reconstructShape hD`. -/
theorem compDominates_threadLenAt_reconstructShape {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    CompDominates (threadLenAt D (Finset.univ.sup α) 0) (reconstructShape hD) :=
  (exists_mem_qlswap_of_mem_lswap (threadLenAt_mem_lswap hD)).choose_spec.2.2

/-- Every Kohnert diagram `D ∈ kohnertDiagrams α` satisfies `ColGaleOrder D`. -/
theorem colGaleOrder_of_mem_kohnertDiagrams {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) : ColGaleOrder D :=
  (mem_kohnertDiagrams_iff.mp hD).colGaleOrder (colGaleOrder_skylineDiagram α)

/-- Every cell of `D ∈ kohnertDiagrams α` has column index strictly below `Finset.univ.sup α`. -/
theorem col_lt_sup_of_mem_kohnertDiagrams {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) {p : Fin n × ℕ} (hp : p ∈ D) :
    p.2 < Finset.univ.sup α := by
  have hreach := mem_kohnertDiagrams_iff.mp hD
  clear hD
  induction hreach generalizing p with
  | refl => exact mem_skylineDiagram_col_lt_sup hp
  | tail _ hstep ih => exact hstep.maxCol_le (fun _ hq ↦ ih hq) p hp

private lemma card_filter_eq_of_flat_eq {γ β : Fin n → ℕ} (hf : flat β = flat γ)
    {L : ℕ} (hL : 0 < L) :
    (Finset.univ.filter fun r : Fin n ↦ γ r = L).card =
      (Finset.univ.filter fun r : Fin n ↦ β r = L).card := by
  rcases flat_eq_iff_orderEmb.mp hf with ⟨hcard, hval⟩
  refine Finset.card_bij (fun r hr ↦ (nonzeroRows β).orderEmbOfFin rfl
      (Fin.cast hcard.symm (((nonzeroRows γ).orderIsoOfFin rfl).symm
        ⟨r, mem_nonzeroRows_iff.mpr ((Finset.mem_filter.mp hr).2 ▸ hL)⟩)))
    ?_ ?_ ?_
  · intro r hr
    have hrγ : γ r = L := (Finset.mem_filter.mp hr).2
    have hrmem : r ∈ nonzeroRows γ := mem_nonzeroRows_iff.mpr (hrγ ▸ hL)
    let j : Fin (nonzeroRows γ).card := ((nonzeroRows γ).orderIsoOfFin rfl).symm ⟨r, hrmem⟩
    have hj_eq : (nonzeroRows γ).orderEmbOfFin rfl j = r :=
      congrArg Subtype.val (((nonzeroRows γ).orderIsoOfFin rfl).apply_symm_apply ⟨r, hrmem⟩)
    have hval' := hval (Fin.cast hcard.symm j)
    have hcast : Fin.cast hcard (Fin.cast hcard.symm j) = j := by ext; rfl
    rw [hcast, hj_eq, hrγ] at hval'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval'⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := ((nonzeroRows β).orderEmbOfFin rfl).injective heq
    have h2 : ((nonzeroRows γ).orderIsoOfFin rfl).symm
        ⟨r₁, mem_nonzeroRows_iff.mpr ((Finset.mem_filter.mp hr₁).2 ▸ hL)⟩ =
        ((nonzeroRows γ).orderIsoOfFin rfl).symm
          ⟨r₂, mem_nonzeroRows_iff.mpr ((Finset.mem_filter.mp hr₂).2 ▸ hL)⟩ :=
      Fin.ext (by simpa using congrArg Fin.val h1)
    exact congrArg Subtype.val (((nonzeroRows γ).orderIsoOfFin rfl).symm.injective h2)
  · intro s hs
    have hsβ : β s = L := (Finset.mem_filter.mp hs).2
    have hsmem : s ∈ nonzeroRows β := mem_nonzeroRows_iff.mpr (hsβ ▸ hL)
    let i : Fin (nonzeroRows β).card := ((nonzeroRows β).orderIsoOfFin rfl).symm ⟨s, hsmem⟩
    let j : Fin (nonzeroRows γ).card := Fin.cast hcard i
    let r : Fin n := (nonzeroRows γ).orderEmbOfFin rfl j
    have hi_eq : (nonzeroRows β).orderEmbOfFin rfl i = s :=
      congrArg Subtype.val (((nonzeroRows β).orderIsoOfFin rfl).apply_symm_apply ⟨s, hsmem⟩)
    have hr_val : γ r = L := by
      have := hval i
      have hji : j = Fin.cast hcard i := rfl
      rw [← hji] at this; rw [← this, hi_eq, hsβ]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_val⟩, ?_⟩
    have hrmem : r ∈ nonzeroRows γ := mem_nonzeroRows_iff.mpr (hr_val ▸ hL)
    have hj_eq : ((nonzeroRows γ).orderIsoOfFin rfl).symm ⟨r, hrmem⟩ = j := by
      apply ((nonzeroRows γ).orderIsoOfFin rfl).injective; ext; simp [r]
    simp only [hj_eq]
    have hcast : Fin.cast hcard.symm j = i := by ext; rfl
    rw [hcast, hi_eq]

private lemma galeSetLe_threadLenAt_sdiff {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) {c L : ℕ} :
    let M := Finset.univ.sup α
    let u := threadLenAt D M (c + 1)
    let V := Finset.univ.filter fun v : Fin n ↦ u v = L
    let W := Finset.univ.filter fun v : Fin n ↦ L < u v
    GaleSetLe W (diagramColSet D c) ∧
    (c + 1 < L → GaleSetLe V (diagramColSet D c \ greedyMatch W (diagramColSet D c))) := by
  intro M u V W
  have hsupp_eq : (Finset.univ.filter fun v : Fin n ↦ 0 < u v) = diagramColSet D (c + 1) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
    by_cases hc1 : c + 1 < M
    · exact threadLenAt_pos_iff D hc1
    · rw [threadLenAt_of_ge D (by omega)]
      simp only [Pi.zero_apply, lt_self_iff_false, false_iff, mem_diagramColSet_iff]
      intro hmem; have := col_lt_sup_of_mem_kohnertDiagrams hD hmem; omega
  have hgale_all : GaleSetLe (Finset.univ.filter fun v : Fin n ↦ 0 < u v) (diagramColSet D c) := by
    rw [hsupp_eq]; exact colGaleOrder_of_mem_kohnertDiagrams hD c
  have hW_sub : W ⊆ Finset.univ.filter fun v : Fin n ↦ 0 < u v := fun v hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv).2; omega⟩
  refine ⟨galeSetLe_of_subset_left hW_sub hgale_all, fun hcL ↦ ?_⟩
  have hdisj : Disjoint W V := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hWV_sub : W ∪ V ⊆ Finset.univ.filter fun v : Fin n ↦ 0 < u v := by
    intro v hv; rcases Finset.mem_union.mp hv with hvW | hvV
    · exact hW_sub hvW
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hvV).2; omega⟩
  exact galeSetLe_sdiff_greedyMatch hdisj (galeSetLe_of_subset_left hWV_sub hgale_all)

/-- Fiber cardinality invariance: for every `D ∈ kohnertDiagrams α`, level `0 < L`, and column
`c < L`, the `L`-fiber of `threadLenAt D (sup α) c` has the same cardinality as the `L`-fiber of
`reconstructShape hD`. -/
theorem card_filter_threadLenAt_eq {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) {L c : ℕ} (hL : 0 < L) (hc : c < L) :
    (Finset.univ.filter fun x : Fin n ↦ threadLenAt D (Finset.univ.sup α) c x = L).card =
      (Finset.univ.filter fun r : Fin n ↦ reconstructShape hD r = L).card := by
  rw [← card_filter_eq_of_flat_eq (flat_reconstructShape hD) hL]
  induction c with
  | zero => rfl
  | succ c ih =>
    have hc_lt : c < L := Nat.lt_of_succ_lt hc
    rw [← ih hc_lt]
    set M := Finset.univ.sup α
    by_cases hcM : c < M
    · have hu : ∀ v : Fin n, 0 < threadLenAt D M (c + 1) v → c + 1 < threadLenAt D M (c + 1) v :=
        fun v hv ↦ threadLenAt_gt_of_pos D M c hv
      rw [threadLenAt_step D hcM, threadStep_fiber hu hc]
      exact (card_greedyMatch ((galeSetLe_threadLenAt_sdiff hD).2 hc)).symm
    · rw [threadLenAt_of_ge D (by omega : M ≤ c + 1), threadLenAt_of_ge D (by omega : M ≤ c)]

/-- Number of rows strictly below `r` having the same length as `r` in weak composition `β`. -/
def rowRank (β : Fin n → ℕ) (r : Fin n) : ℕ :=
  ((Finset.Iio r).filter fun r' : Fin n ↦ β r' = β r).card

/-- `rowRank β r` is strictly smaller than the size of the `β r`-fiber of `β`. -/
theorem rowRank_lt_card (β : Fin n → ℕ) (r : Fin n) :
    rowRank β r < (Finset.univ.filter fun r' : Fin n ↦ β r' = β r).card := by
  have hss : (Finset.Iio r).filter (fun r' : Fin n ↦ β r' = β r) ⊂
      Finset.univ.filter (fun r' : Fin n ↦ β r' = β r) := by
    rw [Finset.ssubset_iff_of_subset (fun r' hr' ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr').2⟩)]
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, by simp⟩
  exact Finset.card_lt_card hss

private lemma rowRank_strictMono {β : Fin n → ℕ} {r₁ r₂ : Fin n}
    (hlt : r₁ < r₂) (heq : β r₁ = β r₂) :
    rowRank β r₁ < rowRank β r₂ := by
  have hss : (Finset.Iio r₁).filter (fun r' : Fin n ↦ β r' = β r₁) ⊂
      (Finset.Iio r₂).filter (fun r' : Fin n ↦ β r' = β r₂) := by
    rw [heq, Finset.ssubset_iff_of_subset (fun r' hr' ↦ by
        rcases Finset.mem_filter.mp hr' with ⟨hr1, hβ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hr1).trans hlt), hβ⟩)]
    exact ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hlt, heq⟩, by simp⟩
  exact Finset.card_lt_card hss

private lemma rowRank_inj {β : Fin n → ℕ} {r₁ r₂ : Fin n}
    (heq_len : β r₁ = β r₂) (heq_rank : rowRank β r₁ = rowRank β r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd heq_rank (ne_of_lt (rowRank_strictMono hlt heq_len))
  · rfl
  · exact absurd heq_rank.symm (ne_of_lt (rowRank_strictMono hgt heq_len.symm))

/-- The reconstructed skyline filling of shape `reconstructShape hD` associated to a Kohnert diagram
`D ∈ kohnertDiagrams α`: in column `c`, the `j`-th row of length `L = β r` receives the `j`-th
element of the `L`-fiber of `threadLenAt D (Finset.univ.sup α) c`. -/
noncomputable def reconstructFilling {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) : SkylineFilling (reconstructShape hD) :=
  fun r c ↦
    let M := Finset.univ.sup α
    let F := Finset.univ.filter fun x : Fin n ↦ threadLenAt D M c.1 x = reconstructShape hD r
    have hcard : F.card = (Finset.univ.filter fun r' : Fin n ↦
        reconstructShape hD r' = reconstructShape hD r).card :=
      card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c.1) c.isLt) c.isLt
    F.orderEmbOfFin hcard
      ⟨rowRank (reconstructShape hD) r, hcard ▸ rowRank_lt_card (reconstructShape hD) r⟩

private lemma reconstructFilling_mem_fiber {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (r : Fin n) (c : Fin (reconstructShape hD r)) :
    threadLenAt D (Finset.univ.sup α) c.1 (reconstructFilling hD r c) = reconstructShape hD r := by
  have hcard := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c.1) c.isLt) c.isLt
  have hmem := Finset.orderEmbOfFin_mem
    (Finset.univ.filter fun x : Fin n ↦
      threadLenAt D (Finset.univ.sup α) c.1 x = reconstructShape hD r)
    hcard ⟨rowRank (reconstructShape hD) r, hcard ▸ rowRank_lt_card (reconstructShape hD) r⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma reconstructFilling_congr {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) {r₁ r₂ : Fin n} (hr : r₁ = r₂)
    {c : ℕ} (h1 : c < reconstructShape hD r₁) (h2 : c < reconstructShape hD r₂) :
    reconstructFilling hD r₁ ⟨c, h1⟩ = reconstructFilling hD r₂ ⟨c, h2⟩ := by
  subst hr; rfl

private lemma orderEmbOfFin_eq_of_eq {s t : Finset (Fin n)} {k₁ k₂ : ℕ}
    (hst : s = t) (hs : s.card = k₁) (ht : t.card = k₂)
    (i₁ : Fin k₁) (i₂ : Fin k₂) (hi : i₁.1 = i₂.1) :
    s.orderEmbOfFin hs i₁ = t.orderEmbOfFin ht i₂ := by
  subst hst; subst hs; subst ht
  exact congrArg (s.orderEmbOfFin rfl) (Fin.ext hi)

private lemma reconstructFilling_zero {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    ∃ hcard : (nonzeroRows (reconstructShape hD)).card =
        (nonzeroRows (threadLenAt D (Finset.univ.sup α) 0)).card,
      ∀ (j : Fin (nonzeroRows (reconstructShape hD)).card)
        (h0 : 0 < reconstructShape hD ((nonzeroRows (reconstructShape hD)).orderEmbOfFin rfl j)),
        reconstructFilling hD ((nonzeroRows (reconstructShape hD)).orderEmbOfFin rfl j) ⟨0, h0⟩ =
          (nonzeroRows (threadLenAt D (Finset.univ.sup α) 0)).orderEmbOfFin rfl
            (Fin.cast hcard j) := by
  let M := Finset.univ.sup α
  let β := reconstructShape hD
  let γ := threadLenAt D M 0
  rcases flat_eq_iff_orderEmb.mp (flat_reconstructShape hD) with ⟨hcard, hval⟩
  refine ⟨hcard, fun j h0 ↦ ?_⟩
  let r : Fin n := (nonzeroRows β).orderEmbOfFin rfl j
  let x : Fin n := (nonzeroRows γ).orderEmbOfFin rfl (Fin.cast hcard j)
  have hγx : γ x = β r := (hval j).symm
  let Fβ := Finset.univ.filter fun r' : Fin n ↦ β r' = β r
  let Fγ := Finset.univ.filter fun x' : Fin n ↦ γ x' = β r
  have hcard_F : Fγ.card = Fβ.card := card_filter_threadLenAt_eq hD h0 h0
  let eγ_F : Fin Fβ.card ↪o Fin n := Fγ.orderEmbOfFin hcard_F
  have hpos_x : x ∈ Fγ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγx⟩
  have hx_range : x ∈ Set.range eγ_F := by rw [Finset.range_orderEmbOfFin]; exact hpos_x
  rcases hx_range with ⟨idx_x, hidx_x⟩
  have hidx_eq : idx_x.1 = rowRank β r := by
    have hcard_x : idx_x.1 = ((Finset.Iio x).filter fun x' : Fin n ↦ γ x' = β r).card := by
      have him : (Finset.Iio x).filter (fun x' : Fin n ↦ γ x' = β r) =
          (Finset.Iio idx_x).image eγ_F := by
        ext z; simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image]
        constructor
        · rintro ⟨hzx, hzγ⟩
          have hzF : z ∈ Fγ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzγ⟩
          have : z ∈ Set.range eγ_F := by rw [Finset.range_orderEmbOfFin]; exact hzF
          rcases this with ⟨t, rfl⟩
          exact ⟨t, eγ_F.lt_iff_lt.mp (hidx_x ▸ hzx), rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨hidx_x ▸ eγ_F.strictMono ht,
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fγ hcard_F t)).2⟩
      rw [him, Finset.card_image_of_injective _ eγ_F.injective, Fin.card_Iio]
    rw [hcard_x, rowRank]
    refine Finset.card_bij (fun x' hx' ↦
        (nonzeroRows β).orderEmbOfFin rfl
          (Fin.cast hcard.symm (((nonzeroRows γ).orderIsoOfFin rfl).symm
            ⟨x', mem_nonzeroRows_iff.mpr ((Finset.mem_filter.mp hx').2 ▸ h0)⟩)))
      ?_ ?_ ?_
    · intro x' hx'
      rcases Finset.mem_filter.mp hx' with ⟨hx'x, hx'γ⟩
      have hx'mem : x' ∈ nonzeroRows γ := mem_nonzeroRows_iff.mpr (hx'γ ▸ h0)
      let k : Fin (nonzeroRows γ).card := ((nonzeroRows γ).orderIsoOfFin rfl).symm ⟨x', hx'mem⟩
      have hk_eq : (nonzeroRows γ).orderEmbOfFin rfl k = x' :=
        congrArg Subtype.val (((nonzeroRows γ).orderIsoOfFin rfl).apply_symm_apply ⟨x', hx'mem⟩)
      have hk_lt : k < Fin.cast hcard j :=
        ((nonzeroRows γ).orderEmbOfFin rfl).lt_iff_lt.mp
          (by rw [hk_eq]; exact Finset.mem_Iio.mp hx'x)
      have hk'_lt : Fin.cast hcard.symm k < j := hk_lt
      have hk'_val : β ((nonzeroRows β).orderEmbOfFin rfl (Fin.cast hcard.symm k)) = β r := by
        have h1 := hval (Fin.cast hcard.symm k)
        have hcast : Fin.cast hcard (Fin.cast hcard.symm k) = k := by ext; rfl
        rw [hcast, hk_eq] at h1
        exact h1.trans hx'γ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Iio.mpr (((nonzeroRows β).orderEmbOfFin rfl).strictMono hk'_lt), hk'_val⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := ((nonzeroRows β).orderEmbOfFin rfl).injective heq
      have h2 : ((nonzeroRows γ).orderIsoOfFin rfl).symm
          ⟨x₁, mem_nonzeroRows_iff.mpr ((Finset.mem_filter.mp hx₁).2 ▸ h0)⟩ =
          ((nonzeroRows γ).orderIsoOfFin rfl).symm
            ⟨x₂, mem_nonzeroRows_iff.mpr ((Finset.mem_filter.mp hx₂).2 ▸ h0)⟩ :=
        Fin.ext (by simpa using congrArg Fin.val h1)
      exact congrArg Subtype.val (((nonzeroRows γ).orderIsoOfFin rfl).symm.injective h2)
    · intro r' hr'
      rcases Finset.mem_filter.mp hr' with ⟨hr'r, hr'β⟩
      have hr'mem : r' ∈ nonzeroRows β := mem_nonzeroRows_iff.mpr (hr'β ▸ h0)
      let i : Fin (nonzeroRows β).card := ((nonzeroRows β).orderIsoOfFin rfl).symm ⟨r', hr'mem⟩
      have hi_eq : (nonzeroRows β).orderEmbOfFin rfl i = r' :=
        congrArg Subtype.val (((nonzeroRows β).orderIsoOfFin rfl).apply_symm_apply ⟨r', hr'mem⟩)
      have hi_lt : i < j :=
        ((nonzeroRows β).orderEmbOfFin rfl).lt_iff_lt.mp
          (by rw [hi_eq]; exact Finset.mem_Iio.mp hr'r)
      let k : Fin (nonzeroRows γ).card := Fin.cast hcard i
      let x' : Fin n := (nonzeroRows γ).orderEmbOfFin rfl k
      have hx'γ : γ x' = β r := by
        have h1 : β ((nonzeroRows β).orderEmbOfFin rfl i) = γ x' := hval i
        rw [hi_eq, hr'β] at h1
        exact h1.symm
      have hx'lt : x' < x :=
        ((nonzeroRows γ).orderEmbOfFin rfl).strictMono (show k < Fin.cast hcard j from hi_lt)
      refine ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hx'lt, hx'γ⟩, ?_⟩
      have hx'mem : x' ∈ nonzeroRows γ := mem_nonzeroRows_iff.mpr (hx'γ ▸ h0)
      have hk_eq : ((nonzeroRows γ).orderIsoOfFin rfl).symm ⟨x', hx'mem⟩ = k := by
        apply ((nonzeroRows γ).orderIsoOfFin rfl).injective; ext; simp [x']
      simp only [hk_eq]
      have hcast : Fin.cast hcard.symm k = i := by ext; rfl
      rw [hcast, hi_eq]
  have hfin : (⟨rowRank β r, rowRank_lt_card β r⟩ : Fin Fβ.card) = idx_x := Fin.ext hidx_eq.symm
  change eγ_F ⟨rowRank β r, rowRank_lt_card β r⟩ = x
  rw [hfin]; exact hidx_x

private lemma reconstructFilling_row_antitone {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (r : Fin n) (c₁ c₂ : Fin (reconstructShape hD r))
    (hle : c₁ ≤ c₂) :
    reconstructFilling hD r c₂ ≤ reconstructFilling hD r c₁ := by
  let M := Finset.univ.sup α
  let β := reconstructShape hD
  let T := reconstructFilling hD
  have hstep : ∀ (c : ℕ) (hc1 : c + 1 < β r),
      T r ⟨c + 1, hc1⟩ ≤ T r ⟨c, Nat.lt_of_succ_lt hc1⟩ := by
    intro c hc1
    set L := β r
    have hcM : c < M := by
      have hpos : 0 < threadLenAt D M (c + 1) (T r ⟨c + 1, hc1⟩) := by
        rw [reconstructFilling_mem_fiber hD r ⟨c + 1, hc1⟩]; omega
      by_contra hge; push Not at hge
      rw [threadLenAt_of_ge D (by omega : M ≤ c + 1)] at hpos; simp at hpos
    have hu : ∀ v : Fin n, 0 < threadLenAt D M (c + 1) v → c + 1 < threadLenAt D M (c + 1) v :=
      fun v hv ↦ threadLenAt_gt_of_pos D M c hv
    set u := threadLenAt D M (c + 1)
    set V := Finset.univ.filter fun v : Fin n ↦ u v = L
    set W := Finset.univ.filter fun v : Fin n ↦ L < u v
    set S_rem := diagramColSet D c \ greedyMatch W (diagramColSet D c)
    have hg := (galeSetLe_threadLenAt_sdiff hD (c := c) (L := L)).2 hc1
    have hfib_c : (Finset.univ.filter fun x : Fin n ↦ threadLenAt D M c x = L) =
        greedyMatch V S_rem := by
      rw [threadLenAt_step D hcM]; exact threadStep_fiber hu hc1
    have hcard_V : V.card = (Finset.univ.filter fun r' : Fin n ↦ β r' = L).card :=
      card_filter_threadLenAt_eq hD (by omega) hc1
    let j : Fin V.card := ⟨rowRank β r, hcard_V ▸ rowRank_lt_card β r⟩
    have hge := greedyMatch_orderEmb_ge hg j
    have hV_eq : V.orderEmbOfFin rfl j = T r ⟨c + 1, hc1⟩ :=
      orderEmbOfFin_eq_of_eq rfl rfl hcard_V j ⟨rowRank β r, rowRank_lt_card β r⟩ rfl
    have hM_eq : (greedyMatch V S_rem).orderEmbOfFin (card_greedyMatch hg) j =
        T r ⟨c, Nat.lt_of_succ_lt hc1⟩ :=
      orderEmbOfFin_eq_of_eq hfib_c.symm (card_greedyMatch hg)
        (card_filter_threadLenAt_eq hD (by omega) (Nat.lt_of_succ_lt hc1))
        j ⟨rowRank β r, rowRank_lt_card β r⟩ rfl
    rw [← hV_eq, ← hM_eq]; exact hge
  rcases c₁ with ⟨a, ha⟩
  rcases c₂ with ⟨b, hb⟩
  have hab : a ≤ b := Fin.le_def.mp hle
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have : b = a := by omega
    subst this; exact le_rfl
  | succ d ih =>
    have hlt2 : a + d < reconstructShape hD r := by omega
    have hb_eq : b = a + d + 1 := by omega
    have h1 := hstep (a + d) (hb_eq ▸ hb)
    have h2 : T r ⟨b, hb⟩ = T r ⟨a + d + 1, hb_eq ▸ hb⟩ := by subst hb_eq; rfl
    change T r ⟨b, hb⟩ ≤ T r ⟨a, ha⟩
    rw [h2]
    exact h1.trans (ih (a + d) hlt2 (Fin.le_def.mpr (Nat.le_add_right a d))
      (Nat.le_add_right a d) rfl)

private lemma reconstructFilling_firstCol_strictMono {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) {r₁ r₂ : Fin n}
    (h₁ : 0 < reconstructShape hD r₁) (h₂ : 0 < reconstructShape hD r₂) (hlt : r₁ < r₂) :
    reconstructFilling hD r₁ ⟨0, h₁⟩ < reconstructFilling hD r₂ ⟨0, h₂⟩ := by
  let M := Finset.univ.sup α
  let β := reconstructShape hD
  rcases reconstructFilling_zero hD with ⟨hcard, hval⟩
  have hr1_mem : r₁ ∈ nonzeroRows β := mem_nonzeroRows_iff.mpr h₁
  have hr2_mem : r₂ ∈ nonzeroRows β := mem_nonzeroRows_iff.mpr h₂
  let j₁ := ((nonzeroRows β).orderIsoOfFin rfl).symm ⟨r₁, hr1_mem⟩
  let j₂ := ((nonzeroRows β).orderIsoOfFin rfl).symm ⟨r₂, hr2_mem⟩
  have hj1_eq : (nonzeroRows β).orderEmbOfFin rfl j₁ = r₁ :=
    congrArg Subtype.val (((nonzeroRows β).orderIsoOfFin rfl).apply_symm_apply ⟨r₁, hr1_mem⟩)
  have hj2_eq : (nonzeroRows β).orderEmbOfFin rfl j₂ = r₂ :=
    congrArg Subtype.val (((nonzeroRows β).orderIsoOfFin rfl).apply_symm_apply ⟨r₂, hr2_mem⟩)
  have hj_lt : j₁ < j₂ := by
    by_contra hge
    have := ((nonzeroRows β).orderEmbOfFin rfl).monotone (not_lt.mp hge)
    rw [hj1_eq, hj2_eq] at this; exact not_lt_of_ge this hlt
  have he1 : reconstructFilling hD r₁ ⟨0, h₁⟩ =
      (nonzeroRows (threadLenAt D M 0)).orderEmbOfFin rfl (Fin.cast hcard j₁) :=
    (reconstructFilling_congr hD hj1_eq.symm h₁ (hj1_eq.symm ▸ h₁)).trans (hval j₁ _)
  have he2 : reconstructFilling hD r₂ ⟨0, h₂⟩ =
      (nonzeroRows (threadLenAt D M 0)).orderEmbOfFin rfl (Fin.cast hcard j₂) :=
    (reconstructFilling_congr hD hj2_eq.symm h₂ (hj2_eq.symm ▸ h₂)).trans (hval j₂ _)
  rw [he1, he2]
  exact ((nonzeroRows (threadLenAt D M 0)).orderEmbOfFin rfl).strictMono
    (show Fin.cast hcard j₁ < Fin.cast hcard j₂ from hj_lt)

private lemma reconstructFilling_entry_le_row {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (r : Fin n) (c : Fin (reconstructShape hD r)) :
    reconstructFilling hD r c ≤ r := by
  let M := Finset.univ.sup α
  let β := reconstructShape hD
  have h0 : 0 < β r := Nat.lt_of_le_of_lt (Nat.zero_le c.1) c.isLt
  have hle0 := reconstructFilling_row_antitone hD r ⟨0, h0⟩ c (Fin.le_def.mpr (Nat.zero_le c.1))
  refine hle0.trans ?_
  rcases reconstructFilling_zero hD with ⟨hcard, hval⟩
  have hr_mem : r ∈ nonzeroRows β := mem_nonzeroRows_iff.mpr h0
  let j := ((nonzeroRows β).orderIsoOfFin rfl).symm ⟨r, hr_mem⟩
  have hj_eq : (nonzeroRows β).orderEmbOfFin rfl j = r :=
    congrArg Subtype.val (((nonzeroRows β).orderIsoOfFin rfl).apply_symm_apply ⟨r, hr_mem⟩)
  have hdom := (compDominates_iff_orderEmb_le_of_flat_eq (flat_reconstructShape hD).symm).mp
    (compDominates_threadLenAt_reconstructShape hD) (Fin.cast hcard j)
  have hcast : Fin.cast (by
      rw [← length_flat (threadLenAt D M 0), ← length_flat β, (flat_reconstructShape hD).symm])
      (Fin.cast hcard j) = j := by ext; rfl
  rw [hcast, hj_eq] at hdom
  have hT_eq : reconstructFilling hD r ⟨0, h0⟩ =
      (nonzeroRows (threadLenAt D M 0)).orderEmbOfFin rfl (Fin.cast hcard j) :=
    (reconstructFilling_congr hD hj_eq.symm h0 (hj_eq.symm ▸ h0)).trans (hval j _)
  rwa [hT_eq]

private lemma reconstructFilling_col_injective {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (c : ℕ) (r₁ r₂ : Fin n)
    (h₁ : c < reconstructShape hD r₁) (h₂ : c < reconstructShape hD r₂)
    (heq : reconstructFilling hD r₁ ⟨c, h₁⟩ = reconstructFilling hD r₂ ⟨c, h₂⟩) : r₁ = r₂ := by
  let M := Finset.univ.sup α
  have hlen : reconstructShape hD r₁ = reconstructShape hD r₂ := by
    have := congrArg (threadLenAt D M c) heq
    rwa [reconstructFilling_mem_fiber hD r₁ ⟨c, h₁⟩,
      reconstructFilling_mem_fiber hD r₂ ⟨c, h₂⟩] at this
  have hcard1 := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c) h₁) h₁
  have hcard2 := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c) h₂) h₂
  have hr2_lt : rowRank (reconstructShape hD) r₂ <
      (Finset.univ.filter fun r' : Fin n ↦
        reconstructShape hD r' = reconstructShape hD r₁).card := by
    rw [hlen]; exact rowRank_lt_card (reconstructShape hD) r₂
  have he2 : reconstructFilling hD r₂ ⟨c, h₂⟩ =
      (Finset.univ.filter fun x : Fin n ↦
        threadLenAt D M c x = reconstructShape hD r₁).orderEmbOfFin hcard1
        ⟨rowRank (reconstructShape hD) r₂, hr2_lt⟩ :=
    orderEmbOfFin_eq_of_eq (by rw [hlen]) hcard2 hcard1
      ⟨rowRank (reconstructShape hD) r₂, rowRank_lt_card (reconstructShape hD) r₂⟩
      ⟨rowRank (reconstructShape hD) r₂, hr2_lt⟩ rfl
  have hfin := ((Finset.univ.filter fun x : Fin n ↦
    threadLenAt D M c x = reconstructShape hD r₁).orderEmbOfFin hcard1).injective (heq.trans he2)
  exact rowRank_inj hlen (congrArg Fin.val hfin)

private lemma reconstructFilling_no_between {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) (c : ℕ) (r₁ r₂ : Fin n)
    (h₁ : c < reconstructShape hD r₁) (h₂ : c < reconstructShape hD r₂)
    (hlen : reconstructShape hD r₂ < reconstructShape hD r₁)
    (hlt : reconstructFilling hD r₂ ⟨c, h₂⟩ < reconstructFilling hD r₁ ⟨c, h₁⟩) :
    ∃ h₁' : c + 1 < reconstructShape hD r₁,
      reconstructFilling hD r₂ ⟨c, h₂⟩ < reconstructFilling hD r₁ ⟨c + 1, h₁'⟩ := by
  let M := Finset.univ.sup α
  let β := reconstructShape hD
  let T := reconstructFilling hD
  have h1' : c + 1 < reconstructShape hD r₁ := by omega
  refine ⟨h1', ?_⟩
  set L := reconstructShape hD r₁
  have hcM : c < M := by
    have hpos : 0 < threadLenAt D M (c + 1) (T r₁ ⟨c + 1, h1'⟩) := by
      rw [reconstructFilling_mem_fiber hD r₁ ⟨c + 1, h1'⟩]; omega
    by_contra hge; push Not at hge
    rw [threadLenAt_of_ge D (by omega : M ≤ c + 1)] at hpos; simp at hpos
  have hu : ∀ v : Fin n, 0 < threadLenAt D M (c + 1) v → c + 1 < threadLenAt D M (c + 1) v :=
    fun v hv ↦ threadLenAt_gt_of_pos D M c hv
  set u := threadLenAt D M (c + 1)
  set V := Finset.univ.filter fun v : Fin n ↦ u v = L
  set W := Finset.univ.filter fun v : Fin n ↦ L < u v
  set S_rem := diagramColSet D c \ greedyMatch W (diagramColSet D c)
  have hg := (galeSetLe_threadLenAt_sdiff hD (c := c) (L := L)).2 h1'
  have hy_val : threadLenAt D M c (T r₂ ⟨c, h₂⟩) = reconstructShape hD r₂ :=
    reconstructFilling_mem_fiber hD r₂ ⟨c, h₂⟩
  have hy_col : T r₂ ⟨c, h₂⟩ ∈ diagramColSet D c :=
    (threadLenAt_pos_iff D hcM).mp (by rw [hy_val]; omega)
  have hy_not_W : T r₂ ⟨c, h₂⟩ ∉ greedyMatch W (diagramColSet D c) := by
    intro hmem
    have hgt := (threadStep_gt_iff hu (le_of_lt h1')).mpr hmem
    rw [← threadLenAt_step D hcM, hy_val] at hgt; omega
  have hy_Srem : T r₂ ⟨c, h₂⟩ ∈ S_rem := Finset.mem_sdiff.mpr ⟨hy_col, hy_not_W⟩
  have hfib_c : (Finset.univ.filter fun x : Fin n ↦ threadLenAt D M c x = L) =
      greedyMatch V S_rem := by
    rw [threadLenAt_step D hcM]; exact threadStep_fiber hu h1'
  have hy_not_M : T r₂ ⟨c, h₂⟩ ∉ greedyMatch V S_rem := by
    rw [← hfib_c]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hy_val]; omega
  have hcard_V : V.card = (Finset.univ.filter fun r' : Fin n ↦ β r' = L).card :=
    card_filter_threadLenAt_eq hD (by omega) h1'
  let j : Fin V.card := ⟨rowRank β r₁, hcard_V ▸ rowRank_lt_card β r₁⟩
  have hV_eq : V.orderEmbOfFin rfl j = T r₁ ⟨c + 1, h1'⟩ :=
    orderEmbOfFin_eq_of_eq rfl rfl hcard_V j ⟨rowRank β r₁, rowRank_lt_card β r₁⟩ rfl
  have hM_eq : (greedyMatch V S_rem).orderEmbOfFin (card_greedyMatch hg) j = T r₁ ⟨c, h₁⟩ :=
    orderEmbOfFin_eq_of_eq hfib_c.symm (card_greedyMatch hg)
      (card_filter_threadLenAt_eq hD (by omega) h₁)
      j ⟨rowRank β r₁, rowRank_lt_card β r₁⟩ rfl
  have hno := greedyMatch_no_unmatched_between hg hy_Srem hy_not_M j
  rw [hV_eq, hM_eq] at hno
  by_contra hle; push Not at hle
  exact hno ⟨hle, hlt⟩

/-- The reconstructed skyline filling `reconstructFilling hD` is a quasi-key tableau of shape
`reconstructShape hD`. -/
theorem isQuasiKeyTableau_reconstructFilling {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    IsQuasiKeyTableau (reconstructShape hD) (reconstructFilling hD) := by
  let M := Finset.univ.sup α
  let T := reconstructFilling hD
  have hno_cross : ∀ (c : ℕ) (r₁ r₂ : Fin n)
      (h₁ : c < reconstructShape hD r₁) (h₂ : c + 1 < reconstructShape hD r₂),
      r₁ < r₂ → reconstructShape hD r₁ < reconstructShape hD r₂ →
        T r₁ ⟨c, h₁⟩ < T r₂ ⟨c + 1, h₂⟩ := by
    intro c; induction c with
    | zero =>
      intro r₁ r₂ h₁ h₂ hrs hβ
      have hlt0 := reconstructFilling_firstCol_strictMono hD h₁ (Nat.lt_of_succ_lt h₂) hrs
      exact (reconstructFilling_no_between hD 0 r₂ r₁ (Nat.lt_of_succ_lt h₂) h₁ hβ hlt0).choose_spec
    | succ c ih =>
      intro r₁ r₂ h₁ h₂ hrs hβ
      have h1_prev : c < reconstructShape hD r₁ := Nat.lt_of_succ_lt h₁
      have h2_prev : c + 1 < reconstructShape hD r₂ := Nat.lt_of_succ_lt h₂
      have hih := ih r₁ r₂ h1_prev h2_prev hrs hβ
      have hanti := reconstructFilling_row_antitone hD r₁ ⟨c, h1_prev⟩ ⟨c + 1, h₁⟩
        (Fin.le_def.mpr (Nat.le_succ c))
      have hlt_c1 : T r₁ ⟨c + 1, h₁⟩ < T r₂ ⟨c + 1, h2_prev⟩ := lt_of_le_of_lt hanti hih
      exact (reconstructFilling_no_between hD (c + 1) r₂ r₁ h2_prev h₁ hβ hlt_c1).choose_spec
  refine ⟨reconstructFilling_row_antitone hD, reconstructFilling_entry_le_row hD,
    reconstructFilling_col_injective hD,
    fun _ _ h₁ h₂ hlt ↦ reconstructFilling_firstCol_strictMono hD h₁ h₂ hlt, ?_, hno_cross⟩
  intro c r₁ r₂ h₁ h₂ hrs hgt
  rcases lt_trichotomy (reconstructShape hD r₁) (reconstructShape hD r₂) with hltβ | heqβ | hgtβ
  · have h2' : c + 1 < reconstructShape hD r₂ := lt_of_le_of_lt (Nat.succ_le_of_lt h₁) hltβ
    have hnc := hno_cross c r₁ r₂ h₁ h2' hrs hltβ
    have hanti := reconstructFilling_row_antitone hD r₂ ⟨c, h₂⟩ ⟨c + 1, h2'⟩
      (Fin.le_def.mpr (Nat.le_succ c))
    exact absurd (lt_of_lt_of_le hnc hanti) (lt_asymm hgt)
  · exfalso
    have hcard1 := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c) h₁) h₁
    have hcard2 := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c) h₂) h₂
    have hr2_lt : rowRank (reconstructShape hD) r₂ <
        (Finset.univ.filter fun r' : Fin n ↦
          reconstructShape hD r' = reconstructShape hD r₁).card := by
      rw [heqβ]; exact rowRank_lt_card (reconstructShape hD) r₂
    have he2 : T r₂ ⟨c, h₂⟩ =
        (Finset.univ.filter fun x : Fin n ↦
          threadLenAt D M c x = reconstructShape hD r₁).orderEmbOfFin hcard1
          ⟨rowRank (reconstructShape hD) r₂, hr2_lt⟩ :=
      orderEmbOfFin_eq_of_eq (by rw [heqβ]) hcard2 hcard1
        ⟨rowRank (reconstructShape hD) r₂, rowRank_lt_card (reconstructShape hD) r₂⟩
        ⟨rowRank (reconstructShape hD) r₂, hr2_lt⟩ rfl
    have hlt_entries : T r₁ ⟨c, h₁⟩ < T r₂ ⟨c, h₂⟩ := by
      rw [he2]
      exact ((Finset.univ.filter fun x : Fin n ↦
        threadLenAt D M c x = reconstructShape hD r₁).orderEmbOfFin hcard1).strictMono
          (Fin.lt_def.mpr (rowRank_strictMono hrs heqβ))
    exact not_lt_of_gt hgt hlt_entries
  · exact reconstructFilling_no_between hD c r₁ r₂ h₁ h₂ hgtβ hgt

/-- First roundtrip identity: `diagramOfTableau (reconstructFilling hD) = D`. -/
@[simp]
theorem diagramOfTableau_reconstructFilling {α : Fin n → ℕ} {D : Diagram n}
    (hD : D ∈ kohnertDiagrams α) :
    diagramOfTableau (reconstructFilling hD) = D := by
  let M := Finset.univ.sup α
  let β := reconstructShape hD
  let T := reconstructFilling hD
  ext ⟨v, c⟩
  rw [mem_diagramOfTableau_iff]
  constructor
  · rintro ⟨r, hc, rfl⟩
    have hpos : 0 < threadLenAt D M c (T r ⟨c, hc⟩) := by
      rw [reconstructFilling_mem_fiber hD r ⟨c, hc⟩]; omega
    have hcM : c < M := by
      by_contra hge; push Not at hge
      rw [threadLenAt_of_ge D hge] at hpos; simp at hpos
    exact mem_diagramColSet_iff.mp ((threadLenAt_pos_iff D hcM).mp hpos)
  · intro hvD
    have hcM : c < M := col_lt_sup_of_mem_kohnertDiagrams hD hvD
    have hpos : 0 < threadLenAt D M c v :=
      (threadLenAt_pos_iff D hcM).mpr (mem_diagramColSet_iff.mpr hvD)
    set L := threadLenAt D M c v
    have hLc : c < L := (threadLenAt_spec D M c).1 v hpos
    let F_D := Finset.univ.filter fun x : Fin n ↦ threadLenAt D M c x = L
    let F_β := Finset.univ.filter fun r : Fin n ↦ β r = L
    have hcard : F_D.card = F_β.card := card_filter_threadLenAt_eq hD (by omega) hLc
    have hv_range : v ∈ Set.range (F_D.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rcases hv_range with ⟨idx, hv_eq⟩
    let r : Fin n := F_β.orderEmbOfFin rfl idx
    have hrL : β r = L := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F_β rfl idx)).2
    have hcr : c < β r := hrL ▸ hLc
    have hrank : rowRank β r = idx.1 := by
      have him : (Finset.Iio r).filter (fun r' : Fin n ↦ β r' = β r) =
          (Finset.Iio idx).image (F_β.orderEmbOfFin rfl) := by
        ext r'; simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image]
        constructor
        · rintro ⟨hr'r, hr'β⟩
          have hr'F : r' ∈ F_β := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'β.trans hrL⟩
          have : r' ∈ Set.range (F_β.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hr'F
          rcases this with ⟨t, rfl⟩
          exact ⟨t, (F_β.orderEmbOfFin rfl).lt_iff_lt.mp hr'r, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(F_β.orderEmbOfFin rfl).strictMono ht,
            (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F_β rfl t)).2.trans hrL.symm⟩
      rw [rowRank, him, Finset.card_image_of_injective _ (F_β.orderEmbOfFin rfl).injective,
        Fin.card_Iio]
    refine ⟨r, hcr, ?_⟩
    have hcard_r := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c) hcr) hcr
    exact (orderEmbOfFin_eq_of_eq (by dsimp only [F_D]; rw [hrL]) hcard_r hcard
      ⟨rowRank β r, rowRank_lt_card β r⟩ idx hrank).trans hv_eq

/-- Second roundtrip identity (shape): reconstructing from `diagramOfTableau T` recovers `β`
whenever `β ∈ qlswap α` and `T` is a quasi-key tableau of shape `β`. -/
theorem reconstructShape_diagramOfTableau {α β : Fin n → ℕ} (hβ : β ∈ qlswap α)
    {T : SkylineFilling β} (hT : IsQuasiKeyTableau β T) :
    reconstructShape (diagramOfTableau_mem_kohnertDiagrams (qlswap_subset_lswap α hβ) hT) = β := by
  have hD := diagramOfTableau_mem_kohnertDiagrams (qlswap_subset_lswap α hβ) hT
  set M := Finset.univ.sup α
  have hM_le : Finset.univ.sup β ≤ M := Finset.sup_le fun r _ ↦ by
    rcases (mem_lswap_iff.mp (qlswap_subset_lswap α hβ)).exists_perm with ⟨w, hw⟩
    rw [hw]; exact Finset.le_sup (f := α) (Finset.mem_univ (w r))
  have hlen0 : threadLenAt (diagramOfTableau T) M 0 = tableauLenAt T 0 :=
    threadLenAt_diagramOfTableau hT hM_le 0
  have hflat_eq : flat (threadLenAt (diagramOfTableau T) M 0) = flat β := by
    rw [hlen0, flat_eq_iff_orderEmb]
    let e_T : Fin (nonzeroRows β).card ↪o Fin n :=
      OrderEmbedding.ofStrictMono
        (fun j ↦ T ((nonzeroRows β).orderEmbOfFin rfl j)
          ⟨0, mem_nonzeroRows_iff.mp (Finset.orderEmbOfFin_mem (nonzeroRows β) rfl j)⟩)
        (fun j₁ j₂ hj ↦ hT.firstCol_strictMono _ _ _ _
          (((nonzeroRows β).orderEmbOfFin rfl).strictMono hj))
    have hnz : nonzeroRows (tableauLenAt T 0) = Finset.univ.image e_T := by
      ext v
      simp only [mem_nonzeroRows_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hpos
        by_cases hv : v ∈ diagramColSet (diagramOfTableau T) 0
        · rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hv) with ⟨r, hr0, hTr⟩
          have hr_range : r ∈ Set.range ((nonzeroRows β).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact mem_nonzeroRows_iff.mpr hr0
          rcases hr_range with ⟨j, rfl⟩
          exact ⟨j, hTr⟩
        · rw [tableauLenAt_eq_zero_of_notMem hv] at hpos; omega
      · rintro ⟨j, rfl⟩
        have h0 := mem_nonzeroRows_iff.mp (Finset.orderEmbOfFin_mem (nonzeroRows β) rfl j)
        rw [show e_T j = T ((nonzeroRows β).orderEmbOfFin rfl j) ⟨0, h0⟩ from rfl,
          tableauLenAt_apply_entry hT h0]
        exact h0
    have hcard : (nonzeroRows (tableauLenAt T 0)).card = (nonzeroRows β).card := by
      rw [hnz, Finset.card_image_of_injective _ e_T.injective, Finset.card_univ, Fintype.card_fin]
    have hemb : (e_T : Fin (nonzeroRows β).card → Fin n) =
        (nonzeroRows (tableauLenAt T 0)).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard (fun j ↦ by
        rw [hnz]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) e_T.strictMono
    refine ⟨hcard, fun j ↦ ?_⟩
    have hj_eq : (nonzeroRows (tableauLenAt T 0)).orderEmbOfFin rfl j =
        e_T (Fin.cast hcard j) := by
      have := congrFun hemb.symm (Fin.cast hcard j)
      simpa [Finset.orderEmbOfFin_apply] using this
    rw [hj_eq]
    have h0 := mem_nonzeroRows_iff.mp
      (Finset.orderEmbOfFin_mem (nonzeroRows β) rfl (Fin.cast hcard j))
    exact tableauLenAt_apply_entry hT h0
  exact flat_injOn_qlswap α (reconstructShape_mem_qlswap hD) hβ
    ((flat_reconstructShape hD).trans hflat_eq)

/-- Second roundtrip identity (filling): reconstructing from `diagramOfTableau T` recovers `T`
whenever `β ∈ qlswap α` and `T` is a quasi-key tableau of shape `β`. -/
theorem reconstructFilling_diagramOfTableau {α β : Fin n → ℕ} (hβ : β ∈ qlswap α)
    {T : SkylineFilling β} (hT : IsQuasiKeyTableau β T) (r : Fin n) (c : Fin (β r)) :
    reconstructFilling (diagramOfTableau_mem_kohnertDiagrams (qlswap_subset_lswap α hβ) hT) r
      ⟨c.1, (reconstructShape_diagramOfTableau hβ hT).symm ▸ c.isLt⟩ = T r c := by
  have hD := diagramOfTableau_mem_kohnertDiagrams (qlswap_subset_lswap α hβ) hT
  have hshape : reconstructShape hD = β := reconstructShape_diagramOfTableau hβ hT
  let M := Finset.univ.sup α
  have hM_le : Finset.univ.sup β ≤ M := Finset.sup_le fun r' _ ↦ by
    rcases (mem_lswap_iff.mp (qlswap_subset_lswap α hβ)).exists_perm with ⟨w, hw⟩
    rw [hw]; exact Finset.le_sup (f := α) (Finset.mem_univ (w r'))
  have hlen_eq : threadLenAt (diagramOfTableau T) M c.1 = tableauLenAt T c.1 :=
    threadLenAt_diagramOfTableau hT hM_le c.1
  let L := β r
  have hrL : reconstructShape hD r = L := congrFun hshape r
  have hcr_rec : c.1 < reconstructShape hD r := by rw [hrL]; exact c.isLt
  let F := Finset.univ.filter fun x : Fin n ↦ threadLenAt (diagramOfTableau T) M c.1 x = L
  have hcard_r := card_filter_threadLenAt_eq hD
    (Nat.lt_of_le_of_lt (Nat.zero_le c.1) hcr_rec) hcr_rec
  have hcard_F : F.card = (Finset.univ.filter fun r' : Fin n ↦ β r' = L).card := by
    have h1 := card_filter_threadLenAt_eq hD (Nat.lt_of_le_of_lt (Nat.zero_le c.1) c.isLt) c.isLt
    simpa only [F, hshape] using h1
  have hTr_mem : T r c ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hlen_eq, tableauLenAt_apply_entry hT c.isLt]⟩
  have hTr_range : T r c ∈ Set.range (F.orderEmbOfFin hcard_F) := by
    rw [Finset.range_orderEmbOfFin]; exact hTr_mem
  rcases hTr_range with ⟨idx, hidx⟩
  have hidx_eq : idx.1 = rowRank β r := by
    have him : (Finset.Iio (T r c)).filter
        (fun x : Fin n ↦ threadLenAt (diagramOfTableau T) M c.1 x = L) =
        (Finset.Iio idx).image (F.orderEmbOfFin hcard_F) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image]
      constructor
      · rintro ⟨hxT, htx⟩
        have : x ∈ Set.range (F.orderEmbOfFin hcard_F) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx⟩
        rcases this with ⟨t, rfl⟩
        exact ⟨t, (F.orderEmbOfFin hcard_F).lt_iff_lt.mp (hidx ▸ hxT), rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨hidx ▸ (F.orderEmbOfFin hcard_F).strictMono ht,
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F hcard_F t)).2⟩
    rw [← Fin.card_Iio idx,
      ← Finset.card_image_of_injective _ (F.orderEmbOfFin hcard_F).injective, ← him, rowRank]
    refine (Finset.card_bij
      (fun r' (hr' : r' ∈ (Finset.Iio r).filter (fun r' : Fin n ↦ β r' = β r)) ↦
        T r' ⟨c.1, (Finset.mem_filter.mp hr').2.symm ▸ c.isLt⟩)
      ?_ ?_ ?_).symm
    · intro r' hr'
      rcases Finset.mem_filter.mp hr' with ⟨hr'r, hr'L⟩
      have hcr' : c.1 < β r' := hr'L.symm ▸ c.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr
        (hT.col_strictMono_of_eq_len (Finset.mem_Iio.mp hr'r) hr'L c.1 hcr' c.isLt),
        by rw [hlen_eq, tableauLenAt_apply_entry hT hcr', hr'L]⟩
    · intro r₁ _ r₂ _ heq; exact hT.col_injective c.1 r₁ r₂ _ _ heq
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxT, htx⟩
      have hxS : x ∈ diagramColSet (diagramOfTableau T) c.1 := by
        by_contra hnot
        have h0 : tableauLenAt T c.1 x = 0 := tableauLenAt_eq_zero_of_notMem hnot
        rw [hlen_eq, h0] at htx
        have : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le c.1) c.isLt; omega
      rcases mem_diagramOfTableau_iff.mp (mem_diagramColSet_iff.mp hxS) with ⟨r', hcr', hTr'⟩
      have hr'L : β r' = L := by
        rw [← tableauLenAt_apply_entry hT hcr', hTr', ← hlen_eq]; exact htx
      have hr'lt : r' < r := by
        by_contra hge
        rcases (not_lt.mp hge).eq_or_lt with rfl | hgt
        · exact (Finset.mem_Iio.mp hxT).ne hTr'.symm
        · exact not_lt_of_gt (hTr' ▸ Finset.mem_Iio.mp hxT)
            (hT.col_strictMono_of_eq_len hgt hr'L.symm c.1 c.isLt hcr')
      exact ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hr'lt, hr'L⟩, hTr'⟩
  have hrank_eq : rowRank (reconstructShape hD) r = idx.1 := by
    rw [hshape]; exact hidx_eq.symm
  exact (orderEmbOfFin_eq_of_eq (by dsimp only [F]; rw [hrL]) hcard_r hcard_F
    ⟨rowRank (reconstructShape hD) r, rowRank_lt_card (reconstructShape hD) r⟩ idx
    hrank_eq).trans hidx

end Reconstruction

/-! ### Assaf--Searles Bijection and Quasi-Key Expansion -/

section Expansion

variable {n : ℕ}

private lemma sigma_quasiKeyTableau_ext {α : Fin n → ℕ}
    {β₁ β₂ : { β : Fin n → ℕ // β ∈ qlswap α }}
    {T₁ : QuasiKeyTableau β₁.1} {T₂ : QuasiKeyTableau β₂.1}
    (hβ : β₁ = β₂)
    (hT : ∀ (r : Fin n) (c : Fin (β₂.1 r)),
      T₁.1 r ⟨c.1, (congrArg Subtype.val hβ).symm ▸ c.isLt⟩ = T₂.1 r c) :
    (⟨β₁, T₁⟩ : (β : { β : Fin n → ℕ // β ∈ qlswap α }) × QuasiKeyTableau β.1) = ⟨β₂, T₂⟩ := by
  subst hβ
  congr 1
  exact Subtype.ext (funext fun r ↦ funext fun c ↦ hT r c)

/-- The Assaf--Searles combinatorial bijection between Kohnert diagrams of `α` and quasi-key
tableaux of shapes `β ∈ qlswap α`. -/
noncomputable def kohnertDiagramsEquivQuasiKeyTableaux (α : Fin n → ℕ) :
    { D : Diagram n // D ∈ kohnertDiagrams α } ≃
      (β : { β : Fin n → ℕ // β ∈ qlswap α }) × QuasiKeyTableau β.1 where
  toFun D :=
    ⟨⟨reconstructShape D.2, reconstructShape_mem_qlswap D.2⟩,
      ⟨reconstructFilling D.2, isQuasiKeyTableau_reconstructFilling D.2⟩⟩
  invFun p :=
    ⟨diagramOfTableau p.2.1,
      diagramOfTableau_mem_kohnertDiagrams (qlswap_subset_lswap α p.1.2) p.2.2⟩
  left_inv D := Subtype.ext (diagramOfTableau_reconstructFilling D.2)
  right_inv p := by
    rcases p with ⟨⟨β, hβ⟩, ⟨T, hT⟩⟩
    exact sigma_quasiKeyTableau_ext
      (Subtype.ext (reconstructShape_diagramOfTableau hβ hT))
      (fun r c ↦ reconstructFilling_diagramOfTableau hβ hT r c)

/-- The Assaf--Searles bijection preserves weights: `diagramRowWeight D = fillingWeight T`. -/
theorem diagramRowWeight_kohnertDiagramsEquivQuasiKeyTableaux (α : Fin n → ℕ)
    (D : { D : Diagram n // D ∈ kohnertDiagrams α }) :
    diagramRowWeight D.1 = fillingWeight (kohnertDiagramsEquivQuasiKeyTableaux α D).2.1 := by
  have hdiag : D.1 = diagramOfTableau (kohnertDiagramsEquivQuasiKeyTableaux α D).2.1 :=
    (diagramOfTableau_reconstructFilling D.2).symm
  conv_lhs => rw [hdiag]
  exact diagramRowWeight_diagramOfTableau (kohnertDiagramsEquivQuasiKeyTableaux α D).2.2

/-- **Assaf--Searles Quasi-Key Expansion**: for every weak composition `α : Fin n → ℕ` and every
commutative semiring `R`, the Kohnert polynomial `kohnertPolynomial R α` decomposes as the sum of
`quasiKeyPolynomial R β` over `β ∈ qlswap α`. -/
theorem kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial (R : Type*) [CommSemiring R]
    (α : Fin n → ℕ) :
    kohnertPolynomial R α = ∑ β ∈ qlswap α, quasiKeyPolynomial R β := by
  rw [kohnertPolynomial_def]
  simp_rw [quasiKeyPolynomial_def]
  have h1 : (∑ D ∈ kohnertDiagrams α, compMonomial R (diagramRowWeight D)) =
      ∑ D : { D : Diagram n // D ∈ kohnertDiagrams α }, compMonomial R (diagramRowWeight D.1) :=
    (Finset.sum_coe_sort (kohnertDiagrams α) fun D ↦ compMonomial R (diagramRowWeight D)).symm
  have h2 : (∑ β ∈ qlswap α, ∑ T ∈ quasiKeyTableaux β, compMonomial R (fillingWeight T)) =
      ∑ p : (β : { β : Fin n → ℕ // β ∈ qlswap α }) × QuasiKeyTableau β.1,
        compMonomial R (fillingWeight p.2.1) := by
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (qlswap α)
      (fun β ↦ ∑ T ∈ quasiKeyTableaux β, compMonomial R (fillingWeight T))]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    change (∑ T ∈ quasiKeyTableaux β.1, compMonomial R (fillingWeight T)) =
      ∑ T : QuasiKeyTableau β.1, compMonomial R (fillingWeight T.1)
    rw [← Finset.sum_coe_sort (quasiKeyTableaux β.1) (fun T ↦ compMonomial R (fillingWeight T))]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun T ↦ by rw [mem_quasiKeyTableaux_iff])
      _ _ fun _ ↦ rfl
  rw [h1, h2]
  exact Fintype.sum_equiv (kohnertDiagramsEquivQuasiKeyTableaux α) _ _ fun D ↦
    congrArg (compMonomial R) (diagramRowWeight_kohnertDiagramsEquivQuasiKeyTableaux α D)

/-- Cardinality corollary of the Assaf--Searles bijection: the number of Kohnert diagrams of `α`
equals the sum of the numbers of quasi-key tableaux over `β ∈ qlswap α`. -/
theorem card_kohnertDiagrams_eq_sum_qlswap_card_quasiKeyTableaux (α : Fin n → ℕ) :
    (kohnertDiagrams α).card = ∑ β ∈ qlswap α, (quasiKeyTableaux β).card := by
  have h := congrArg (fun p : MvPolynomial (Fin n) ℤ ↦ MvPolynomial.eval (fun _ ↦ (1 : ℤ)) p)
    (kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial ℤ α)
  have heval_k : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (kohnertPolynomial ℤ α) =
      ((kohnertDiagrams α).card : ℤ) := by
    rw [kohnertPolynomial_def, map_sum]; simp [compMonomial_eq_prod_X_pow]
  have heval_q : ∀ β : Fin n → ℕ,
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (quasiKeyPolynomial ℤ β) =
        ((quasiKeyTableaux β).card : ℤ) := by
    intro β; rw [quasiKeyPolynomial_def, map_sum]; simp [compMonomial_eq_prod_X_pow]
  rw [heval_k, map_sum] at h
  simp_rw [heval_q] at h
  exact_mod_cast h

end Expansion

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private lemma finThree_perm_cases (w : Equiv.Perm (Fin 3)) (α : Fin 3 → ℕ) :
    (α ∘ w = ![α 0, α 1, α 2]) ∨ (α ∘ w = ![α 0, α 2, α 1]) ∨
    (α ∘ w = ![α 1, α 0, α 2]) ∨ (α ∘ w = ![α 1, α 2, α 0]) ∨
    (α ∘ w = ![α 2, α 0, α 1]) ∨ (α ∘ w = ![α 2, α 1, α 0]) := by
  generalize h0 : w 0 = a
  generalize h1 : w 1 = b
  generalize h2 : w 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals first
    | exact absurd (w.injective (h0.trans h1.symm)) (by decide)
    | exact absurd (w.injective (h0.trans h2.symm)) (by decide)
    | exact absurd (w.injective (h1.trans h2.symm)) (by decide)
    | (left; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
    | (right; left; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
    | (right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
    | (right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
    | (right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]; done)
    | (right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2])

/-- Concrete witness: `qlswap ![0, 2, 1] = {![0, 2, 1], ![1, 2, 0]}`. -/
theorem qlswap_finThree_zero_two_one :
    qlswap (![0, 2, 1] : Fin 3 → ℕ) = {(![0, 2, 1] : Fin 3 → ℕ), (![1, 2, 0] : Fin 3 → ℕ)} := by
  ext β
  simp only [mem_qlswap_iff, isQuasiLeftSwap_def, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, hdom⟩
    rcases hl.exists_perm with ⟨w, rfl⟩
    rcases finThree_perm_cases w ![0, 2, 1] with h | h | h | h | h | h
    · exact Or.inl h
    · exfalso; have hc := hl.compDominates; rw [h] at hc; exact absurd (hc (1 : Fin 3)) (by decide)
    · exfalso; have hd := hdom ![0, 2, 1] (isLeftSwap_refl _) (by rw [h]; decide)
      rw [h] at hd; exact absurd (hd (0 : Fin 3)) (by decide)
    · exfalso; have hd := hdom ![0, 2, 1] (isLeftSwap_refl _) (by rw [h]; decide)
      rw [h] at hd; exact absurd (hd (0 : Fin 3)) (by decide)
    · exfalso; have hc := hl.compDominates; rw [h] at hc; exact absurd (hc (1 : Fin 3)) (by decide)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact isQuasiLeftSwap_refl _
    · refine ⟨IsLeftSwapStep.isLeftSwap ⟨(0 : Fin 3), (2 : Fin 3), by decide, by decide, ?_⟩,
        fun τ hτ hf ↦ ?_⟩
      · ext i; fin_cases i <;> decide
      · rcases hτ.exists_perm with ⟨w, rfl⟩
        rcases finThree_perm_cases w ![0, 2, 1] with h | h | h | h | h | h <;> rw [h] at hf ⊢
        · exact absurd hf (by decide)
        · exfalso; have hc := hτ.compDominates; rw [h] at hc
          exact absurd (hc (1 : Fin 3)) (by decide)
        · exact absurd hf (by decide)
        · exact absurd hf (by decide)
        · exfalso; have hc := hτ.compDominates; rw [h] at hc
          exact absurd (hc (1 : Fin 3)) (by decide)
        · exact compDominates_refl _

/-- Concrete expansion witness: `kohnertPolynomial R ![0, 2, 1]` splits as the sum of the two
quasi-key polynomials for `![0, 2, 1]` and `![1, 2, 0]`. -/
theorem kohnertPolynomial_finThree_zero_two_one (R : Type*) [CommSemiring R] :
    kohnertPolynomial R (![0, 2, 1] : Fin 3 → ℕ) =
      quasiKeyPolynomial R (![0, 2, 1] : Fin 3 → ℕ) +
        quasiKeyPolynomial R (![1, 2, 0] : Fin 3 → ℕ) := by
  rw [kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial, qlswap_finThree_zero_two_one,
    Finset.sum_pair (by decide)]

/-- Concrete witness: `kohnertPolynomial R ![0, 1] = quasiKeyPolynomial R ![0, 1]`. -/
theorem kohnertPolynomial_finTwo_zero_one_eq_quasiKeyPolynomial (R : Type*) [CommSemiring R] :
    kohnertPolynomial R (![0, 1] : Fin 2 → ℕ) =
      quasiKeyPolynomial R (![0, 1] : Fin 2 → ℕ) := by
  rw [kohnertPolynomial_finTwo_zero_one, quasiKeyPolynomial_finTwo_zero_one]

/-- Concrete witness: `qlswap ![1, 2] = {![1, 2], ![2, 1]}`. -/
theorem qlswap_finTwo_one_two :
    qlswap (![1, 2] : Fin 2 → ℕ) = {(![1, 2] : Fin 2 → ℕ), (![2, 1] : Fin 2 → ℕ)} := by
  ext β; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hβ
    rcases (mem_qlswap_iff.mp hβ).isLeftSwap.exists_perm with ⟨w, rfl⟩
    generalize h0 : w 0 = a; generalize h1 : w 1 = b
    fin_cases a <;> fin_cases b
    · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · rintro (rfl | rfl)
    · exact self_mem_qlswap _
    · exact mem_qlswap_finTwo_one_two

/-- Concrete expansion witness: `kohnertPolynomial R ![1, 2]` equals the sum of
`quasiKeyPolynomial R ![1, 2]` and `quasiKeyPolynomial R ![2, 1]`. -/
theorem kohnertPolynomial_finTwo_one_two (R : Type*) [CommSemiring R] :
    kohnertPolynomial R (![1, 2] : Fin 2 → ℕ) =
      quasiKeyPolynomial R (![1, 2] : Fin 2 → ℕ) +
        quasiKeyPolynomial R (![2, 1] : Fin 2 → ℕ) := by
  rw [kohnertPolynomial_eq_sum_qlswap_quasiKeyPolynomial, qlswap_finTwo_one_two,
    Finset.sum_pair (by decide)]

end Witnesses

end KeyPolynomial
