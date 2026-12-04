module

public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Computability.TuringMachine.PostCorrespondence.Defs
public import Mathlib.Computability.TuringMachine.PostTuringMachine

import PaperLib.Computability.TuringMachine.PostCorrespondence.TM0Reduction
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Binary Alphabet Encoding and Undecidability of $\omega$PCP

This module establishes the undecidability and non-computable-enumerability of the $\omega$-Post
Correspondence Problem ($\omega$PCP) over the binary alphabet $\mathrm{Fin}\,2$. It constructs
a primitive recursive alphabet-reduction encoding
`PaperLib.PostCorrespondence.encodeInstanceBinary` from arbitrary decidable alphabets $\Gamma$
into $\mathrm{Fin}\,2$, proves finitary subtype restriction
`PaperLib.PostCorrespondence.restrictTM0` for supported `Turing.TM0.Machine`s, compiles a
universal partial recursive program evaluator into a fixed finitary `TM0` machine, and obtains a
computable many-one reduction `PaperLib.PostCorrespondence.codeToOmegaPCP` from the halting
problem for `Nat.Partrec.Code` to the complement of $\omega$PCP solvability over $\mathrm{Fin}\,2$.

## Main declarations

- `PaperLib.PostCorrespondence.encodeSymBinary`,
  `PaperLib.PostCorrespondence.instanceAlphabet`,
  `PaperLib.PostCorrespondence.encodeWordBinary`,
  `PaperLib.PostCorrespondence.encodeTileBinary`,
  `PaperLib.PostCorrespondence.encodeInstanceBinary`: primitive recursive binary alphabet encoding
  $s \mapsto 0\,1^{\mathrm{idx}(s)+1}$ mapping $\omega$PCP instances over any decidable alphabet
  $\Gamma$ to $\omega$PCP instances over $\mathrm{Fin}\,2$.
- `PaperLib.PostCorrespondence.hasOmegaSolution_encodeInstanceBinary_iff`: exact solvability
  preservation `(encodeInstanceBinary P).HasOmegaSolution ↔ P.HasOmegaSolution`.
- `PaperLib.PostCorrespondence.primrec_encodeInstanceBinary`: primitive recursiveness of
  `encodeInstanceBinary` for any `[Primcodable Γ] [DecidableEq Γ]`.
- `PaperLib.PostCorrespondence.restrictTM0`,
  `PaperLib.PostCorrespondence.tm0_eval_restrictTM0_dom`: restriction of a supported
  `Turing.TM0.Machine` to its finite state support subtype `↥S`, preserving termination domains.
- `PaperLib.PostCorrespondence.codeToOmegaPCP`,
  `PaperLib.PostCorrespondence.computable_codeToOmegaPCP`,
  `PaperLib.PostCorrespondence.hasOmegaSolution_codeToOmegaPCP_iff`: computable reduction from
  `Nat.Partrec.Code × ℕ` to binary $\omega$PCP instances such that `(codeToOmegaPCP q)` admits
  an $\omega$-solution if and only if `q.1` diverges on `q.2`.
- `PaperLib.PostCorrespondence.manyOneReducible_pairedHaltingSet_not_hasOmegaSolution`,
  `PaperLib.PostCorrespondence.manyOneReducible_haltingSet_not_hasOmegaSolution`,
  `PaperLib.PostCorrespondence.manyOneReducible_compl_pairedHaltingSet_hasOmegaSolution`,
  `PaperLib.PostCorrespondence.manyOneReducible_compl_haltingSet_hasOmegaSolution`,
  `PaperLib.PostCorrespondence.not_computablePred_hasOmegaSolution`,
  `PaperLib.PostCorrespondence.not_rePred_hasOmegaSolution`: many-one reducibility of the halting
  problem to $\omega$PCP non-solvability (and of the co-c.e. non-halting problem to $\omega$PCP
  solvability) over $\mathrm{Fin}\,2$, showing that binary $\omega$PCP is neither computable
  (`ComputablePred`) nor computably enumerable (`REPred`).
-/

public section

namespace PaperLib.PostCorrespondence

private lemma topWord_apply {Γ : Type*} (f : ℕ → Tile Γ) (n : ℕ) :
    topWord f n = wordSeqAt (fun k ↦ (f k).top) (fun k ↦ (f k).top_ne_nil) n 0 :=
  rfl

private lemma botWord_apply {Γ : Type*} (f : ℕ → Tile Γ) (n : ℕ) :
    botWord f n = wordSeqAt (fun k ↦ (f k).bot) (fun k ↦ (f k).bot_ne_nil) n 0 :=
  rfl

section BinaryEncoding

/-- Binary codeword $0\,1^{\mathrm{idx} + 1}$ over $\mathrm{Fin}\,2$ representing symbol index
$\mathrm{idx} \in \mathbb{N}$. -/
@[expose] def encodeSymBinary (idx : ℕ) : List (Fin 2) :=
  0 :: List.replicate (idx + 1) 1

/-- Definitional unfolding of `PaperLib.PostCorrespondence.encodeSymBinary`. -/
theorem encodeSymBinary_def (idx : ℕ) :
    encodeSymBinary idx = 0 :: List.replicate (idx + 1) 1 :=
  rfl

/-- Every binary symbol codeword is non-empty. -/
@[simp]
theorem encodeSymBinary_ne_nil (idx : ℕ) : encodeSymBinary idx ≠ [] :=
  List.cons_ne_nil _ _

/-- The binary codeword for index `idx` has length `idx + 2`. -/
@[simp]
theorem length_encodeSymBinary (idx : ℕ) : (encodeSymBinary idx).length = idx + 2 := by
  simp [encodeSymBinary]

private lemma getElem_encodeSymBinary_zero (idx : ℕ)
    (h0 : 0 < (encodeSymBinary idx).length := by simp) :
    (encodeSymBinary idx)[0]'h0 = 0 :=
  rfl

private lemma getElem_encodeSymBinary_succ (idx j : ℕ)
    (hj' : j + 1 < (encodeSymBinary idx).length) :
    (encodeSymBinary idx)[j + 1]'hj' = 1 := by
  simp [encodeSymBinary]

/-- Deduplicated list of all alphabet symbols appearing in the tiles of an instance `P`. -/
@[expose] def instanceAlphabet {Γ : Type*} [DecidableEq Γ] (P : Instance Γ) : List Γ :=
  (P.tiles.flatMap (fun t ↦ t.top ++ t.bot)).dedup

/-- Definitional unfolding of `PaperLib.PostCorrespondence.instanceAlphabet`. -/
theorem instanceAlphabet_def {Γ : Type*} [DecidableEq Γ] (P : Instance Γ) :
    instanceAlphabet P = (P.tiles.flatMap (fun t ↦ t.top ++ t.bot)).dedup :=
  rfl

/-- `PaperLib.PostCorrespondence.instanceAlphabet` contains no duplicate symbols. -/
theorem nodup_instanceAlphabet {Γ : Type*} [DecidableEq Γ] (P : Instance Γ) :
    (instanceAlphabet P).Nodup :=
  List.nodup_dedup _

/-- Every symbol appearing in the upper word of a tile of `P` belongs to
`instanceAlphabet P`. -/
theorem mem_instanceAlphabet_of_mem_top {Γ : Type*} [DecidableEq Γ]
    {P : Instance Γ} {t : Tile Γ} {s : Γ} (ht : t ∈ P.tiles) (hs : s ∈ t.top) :
    s ∈ instanceAlphabet P := by
  rw [instanceAlphabet_def, List.mem_dedup, List.mem_flatMap]
  exact ⟨t, ht, List.mem_append_left _ hs⟩

/-- Every symbol appearing in the lower word of a tile of `P` belongs to
`instanceAlphabet P`. -/
theorem mem_instanceAlphabet_of_mem_bot {Γ : Type*} [DecidableEq Γ]
    {P : Instance Γ} {t : Tile Γ} {s : Γ} (ht : t ∈ P.tiles) (hs : s ∈ t.bot) :
    s ∈ instanceAlphabet P := by
  rw [instanceAlphabet_def, List.mem_dedup, List.mem_flatMap]
  exact ⟨t, ht, List.mem_append_right _ hs⟩

/-- Encode a finite word over $\Gamma$ as a binary word over $\mathrm{Fin}\,2$ relative to an
alphabet list `alpha`. -/
@[expose] def encodeWordBinary {Γ : Type*} [DecidableEq Γ]
    (alpha : List Γ) (w : List Γ) : List (Fin 2) :=
  w.flatMap (fun s ↦ encodeSymBinary (alpha.idxOf s))

/-- Encoding the empty word yields the empty binary word. -/
@[simp]
theorem encodeWordBinary_nil {Γ : Type*} [DecidableEq Γ] (alpha : List Γ) :
    encodeWordBinary alpha [] = [] :=
  rfl

/-- Encoding a cons cell prepends the codeword of the head symbol. -/
@[simp]
theorem encodeWordBinary_cons {Γ : Type*} [DecidableEq Γ] (alpha : List Γ) (s : Γ) (w : List Γ) :
    encodeWordBinary alpha (s :: w) =
      encodeSymBinary (alpha.idxOf s) ++ encodeWordBinary alpha w :=
  rfl

/-- Binary word encoding commutes with list concatenation. -/
@[simp]
theorem encodeWordBinary_append {Γ : Type*} [DecidableEq Γ]
    (alpha : List Γ) (w₁ w₂ : List Γ) :
    encodeWordBinary alpha (w₁ ++ w₂) =
      encodeWordBinary alpha w₁ ++ encodeWordBinary alpha w₂ :=
  List.flatMap_append

/-- Encoding a non-empty word yields a non-empty binary word. -/
theorem encodeWordBinary_ne_nil {Γ : Type*} [DecidableEq Γ]
    (alpha : List Γ) (w : List Γ) (hw : w ≠ []) :
    encodeWordBinary alpha w ≠ [] := by
  rcases List.exists_cons_of_ne_nil hw with ⟨s, ws, rfl⟩
  simp [encodeWordBinary_cons]

/-- Encode a tile over $\Gamma$ into a tile over $\mathrm{Fin}\,2$ relative to `alpha`. -/
@[expose] def encodeTileBinary {Γ : Type*} [DecidableEq Γ]
    (alpha : List Γ) (t : Tile Γ) : Tile (Fin 2) where
  top := encodeWordBinary alpha t.top
  bot := encodeWordBinary alpha t.bot
  top_ne_nil := encodeWordBinary_ne_nil alpha t.top t.top_ne_nil
  bot_ne_nil := encodeWordBinary_ne_nil alpha t.bot t.bot_ne_nil

/-- The upper word of an encoded tile is the binary encoding of its upper word. -/
@[simp]
theorem encodeTileBinary_top {Γ : Type*} [DecidableEq Γ] (alpha : List Γ) (t : Tile Γ) :
    (encodeTileBinary alpha t).top = encodeWordBinary alpha t.top :=
  rfl

/-- The lower word of an encoded tile is the binary encoding of its lower word. -/
@[simp]
theorem encodeTileBinary_bot {Γ : Type*} [DecidableEq Γ] (alpha : List Γ) (t : Tile Γ) :
    (encodeTileBinary alpha t).bot = encodeWordBinary alpha t.bot :=
  rfl

/-- Encode an $\omega$PCP instance over an arbitrary decidable alphabet $\Gamma$ into an
$\omega$PCP instance over $\mathrm{Fin}\,2$. -/
@[expose] def encodeInstanceBinary {Γ : Type*} [DecidableEq Γ] (P : Instance Γ) :
    Instance (Fin 2) where
  tiles := P.tiles.map (encodeTileBinary (instanceAlphabet P))

/-- The tile list of `encodeInstanceBinary P` is the image of `P.tiles` under
`encodeTileBinary (instanceAlphabet P)`. -/
@[simp]
theorem encodeInstanceBinary_tiles {Γ : Type*} [DecidableEq Γ] (P : Instance Γ) :
    (encodeInstanceBinary P).tiles = P.tiles.map (encodeTileBinary (instanceAlphabet P)) :=
  rfl

private lemma wordSeqAt_flatMap_eq {Γ β : Type*}
    (w : ℕ → List Γ) (hw : ∀ k, w k ≠ [])
    (φ : Γ → List β) (hφ : ∀ s, φ s ≠ []) (n : ℕ) :
    wordSeqAt (fun k ↦ (w k).flatMap φ)
        (fun k ↦ by
          rcases List.exists_cons_of_ne_nil (hw k) with ⟨s, ws, hws⟩
          rw [hws, List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil (hφ s) _) n 0 =
      wordSeqAt (fun m ↦ φ (wordSeqAt w hw m 0)) (fun _ ↦ hφ _) n 0 := by
  let M := n + 1
  let pref := (List.range M).flatMap w
  let K := pref.length
  have hMK : M ≤ K := le_length_flatMap_range w hw M
  have hnK : n < K := by omega
  have hpref_eq : pref = (List.range K).map (fun m ↦ wordSeqAt w hw m 0) := by
    refine List.ext_getElem (by simp [K]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi_pref : i < ((List.range M).flatMap (fun j ↦ w (0 + j))).length := by
      simpa [pref] using hi1
    have hget := getElem_flatMap_range_wordSeqAt w hw 0 M i hi_pref
    simpa [pref] using hget
  let L₁ := (List.range M).flatMap (fun k ↦ (w k).flatMap φ)
  let L₂ := (List.range K).flatMap (fun m ↦ φ (wordSeqAt w hw m 0))
  have hflat_assoc : ∀ l : List ℕ,
      l.flatMap (fun k ↦ (w k).flatMap φ) = (l.flatMap w).flatMap φ := by
    intro l
    induction l <;> simp [*]
  have hL : L₁ = L₂ := by
    calc
      L₁ = pref.flatMap φ := hflat_assoc (List.range M)
      _ = ((List.range K).map (fun m ↦ wordSeqAt w hw m 0)).flatMap φ := by rw [hpref_eq]
      _ = L₂ := List.flatMap_map _ _ _
  have hnL₂ : n < L₂.length :=
    lt_of_lt_of_le hnK (le_length_flatMap_range (fun m ↦ φ (wordSeqAt w hw m 0)) (fun _ ↦ hφ _) K)
  have hnL₁ : n < L₁.length := by simpa [hL] using hnL₂
  have h1 := getElem_flatMap_range_wordSeqAt (fun k ↦ (w k).flatMap φ)
    (fun k ↦ by
      rcases List.exists_cons_of_ne_nil (hw k) with ⟨s, ws, hws⟩
      rw [hws, List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil (hφ s) _) 0 M n (by simpa [L₁] using hnL₁)
  have h2 := getElem_flatMap_range_wordSeqAt (fun m ↦ φ (wordSeqAt w hw m 0))
    (fun _ ↦ hφ _) 0 K n (by simpa [L₂] using hnL₂)
  simp only [Nat.zero_add] at h1 h2
  have hget_eq : L₁[n]'hnL₁ = L₂[n]'hnL₂ := by congr 1
  exact h1.symm.trans (hget_eq.trans h2)

private lemma wordSeqAt_encodeSymBinary_at_one (a : ℕ → ℕ) (k n : ℕ)
    (hn1 : 1 ≤ n) (hn2 : n < a k + 2) :
    wordSeqAt (fun m ↦ encodeSymBinary (a m)) (fun _ ↦ encodeSymBinary_ne_nil _) n k = 1 := by
  rw [wordSeqAt_eq]
  have hlt : n < (encodeSymBinary (a k)).length := by simpa using hn2
  rw [dite_eq_left hlt]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨j, rfl⟩
  exact getElem_encodeSymBinary_succ (a k) j hlt

private lemma wordSeqAt_encodeSymBinary_at_end (a : ℕ → ℕ) (k : ℕ) :
    wordSeqAt (fun m ↦ encodeSymBinary (a m))
      (fun _ ↦ encodeSymBinary_ne_nil _) (a k + 2) k = 0 := by
  rw [wordSeqAt_eq]
  have hnlt : ¬ (a k + 2 < (encodeSymBinary (a k)).length) := by simp
  rw [dite_eq_right hnlt]
  have hsub : a k + 2 - (encodeSymBinary (a k)).length = 0 := by simp
  rw [hsub, wordSeqAt_zero]
  exact getElem_encodeSymBinary_zero (a (k + 1))

private lemma wordSeqAt_encodeSymBinary_injective (a b : ℕ → ℕ)
    (h : ∀ n : ℕ,
      wordSeqAt (fun m ↦ encodeSymBinary (a m)) (fun _ ↦ encodeSymBinary_ne_nil _) n 0 =
        wordSeqAt (fun m ↦ encodeSymBinary (b m)) (fun _ ↦ encodeSymBinary_ne_nil _) n 0) :
    ∀ m : ℕ, a m = b m := by
  have hshift : ∀ k : ℕ,
      (∀ n : ℕ,
        wordSeqAt (fun m ↦ encodeSymBinary (a m)) (fun _ ↦ encodeSymBinary_ne_nil _) n k =
          wordSeqAt (fun m ↦ encodeSymBinary (b m)) (fun _ ↦ encodeSymBinary_ne_nil _) n k) ∧
      a k = b k := by
    intro k
    induction k with
    | zero =>
      refine ⟨h, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := wordSeqAt_encodeSymBinary_at_end a 0
        have h1 := wordSeqAt_encodeSymBinary_at_one b 0 (a 0 + 2) (by omega) (by omega)
        have heq := h (a 0 + 2)
        rw [h0, h1] at heq
        exact absurd heq (by decide)
      · have h1 := wordSeqAt_encodeSymBinary_at_one a 0 (b 0 + 2) (by omega) (by omega)
        have h0 := wordSeqAt_encodeSymBinary_at_end b 0
        have heq := h (b 0 + 2)
        rw [h1, h0] at heq
        exact absurd heq (by decide)
    | succ k ih =>
      rcases ih with ⟨hk, hak⟩
      have hk1 : ∀ n : ℕ,
          wordSeqAt (fun m ↦ encodeSymBinary (a m)) (fun _ ↦ encodeSymBinary_ne_nil _) n (k + 1) =
            wordSeqAt (fun m ↦ encodeSymBinary (b m))
              (fun _ ↦ encodeSymBinary_ne_nil _) n (k + 1) := by
        intro n
        have hN := hk (a k + 2 + n)
        have ha_step :
            wordSeqAt (fun m ↦ encodeSymBinary (a m)) (fun _ ↦ encodeSymBinary_ne_nil _)
              (a k + 2 + n) k =
            wordSeqAt (fun m ↦ encodeSymBinary (a m)) (fun _ ↦ encodeSymBinary_ne_nil _)
              n (k + 1) := by
          rw [wordSeqAt_eq]
          have hnlt : ¬ (a k + 2 + n < (encodeSymBinary (a k)).length) := by simp
          rw [dite_eq_right hnlt]
          have hsub : a k + 2 + n - (encodeSymBinary (a k)).length = n := by simp
          rw [hsub]
        have hb_step :
            wordSeqAt (fun m ↦ encodeSymBinary (b m)) (fun _ ↦ encodeSymBinary_ne_nil _)
              (a k + 2 + n) k =
            wordSeqAt (fun m ↦ encodeSymBinary (b m)) (fun _ ↦ encodeSymBinary_ne_nil _)
              n (k + 1) := by
          rw [wordSeqAt_eq]
          have hnlt : ¬ (a k + 2 + n < (encodeSymBinary (b k)).length) := by simp [hak]
          rw [dite_eq_right hnlt]
          have hsub : a k + 2 + n - (encodeSymBinary (b k)).length = n := by simp [hak]
          rw [hsub]
        exact ha_step.symm.trans (hN.trans hb_step)
      refine ⟨hk1, ?_⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := wordSeqAt_encodeSymBinary_at_end a (k + 1)
        have h1 := wordSeqAt_encodeSymBinary_at_one b (k + 1) (a (k + 1) + 2) (by omega) (by omega)
        have heq := hk1 (a (k + 1) + 2)
        rw [h0, h1] at heq
        exact absurd heq (by decide)
      · have h1 := wordSeqAt_encodeSymBinary_at_one a (k + 1) (b (k + 1) + 2) (by omega) (by omega)
        have h0 := wordSeqAt_encodeSymBinary_at_end b (k + 1)
        have heq := hk1 (b (k + 1) + 2)
        rw [h1, h0] at heq
        exact absurd heq (by decide)
  exact fun m ↦ (hshift m).2

private lemma topWord_mem_instanceAlphabet {Γ : Type*} [DecidableEq Γ]
    {P : Instance Γ} {f : ℕ → Tile Γ} (hf : ∀ k, f k ∈ P.tiles) (m : ℕ) :
    topWord f m ∈ instanceAlphabet P := by
  have hm : m < (topPrefix f (m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self m)
      (le_length_flatMap_range (fun k ↦ (f k).top) (fun k ↦ (f k).top_ne_nil) (m + 1))
  have hmem : topWord f m ∈ topPrefix f (m + 1) := by
    rw [← getElem_topPrefix f (m + 1) m hm]
    exact List.getElem_mem hm
  have hmem' : topWord f m ∈ (List.range (m + 1)).flatMap (fun k ↦ (f k).top) := hmem
  rw [List.mem_flatMap] at hmem'
  rcases hmem' with ⟨k, -, hkt⟩
  exact mem_instanceAlphabet_of_mem_top (hf k) hkt

private lemma botWord_mem_instanceAlphabet {Γ : Type*} [DecidableEq Γ]
    {P : Instance Γ} {f : ℕ → Tile Γ} (hf : ∀ k, f k ∈ P.tiles) (m : ℕ) :
    botWord f m ∈ instanceAlphabet P := by
  have hm : m < (botPrefix f (m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_succ_self m)
      (le_length_flatMap_range (fun k ↦ (f k).bot) (fun k ↦ (f k).bot_ne_nil) (m + 1))
  have hmem : botWord f m ∈ botPrefix f (m + 1) := by
    rw [← getElem_botPrefix f (m + 1) m hm]
    exact List.getElem_mem hm
  have hmem' : botWord f m ∈ (List.range (m + 1)).flatMap (fun k ↦ (f k).bot) := hmem
  rw [List.mem_flatMap] at hmem'
  rcases hmem' with ⟨k, -, hkb⟩
  exact mem_instanceAlphabet_of_mem_bot (hf k) hkb

/-- **Correctness of Binary Alphabet Encoding**: an $\omega$PCP instance over any decidable
alphabet $\Gamma$ admits an $\omega$-solution if and only if its binary encoding over
$\mathrm{Fin}\,2$ admits an $\omega$-solution. -/
theorem hasOmegaSolution_encodeInstanceBinary_iff {Γ : Type*} [DecidableEq Γ] (P : Instance Γ) :
    (encodeInstanceBinary P).HasOmegaSolution ↔ P.HasOmegaSolution := by
  let alpha := instanceAlphabet P
  constructor
  · rintro ⟨g, hg_mem, hg_eq⟩
    have hex : ∀ k : ℕ, ∃ t ∈ P.tiles, encodeTileBinary alpha t = g k := by
      intro k
      have hk := hg_mem k
      rw [encodeInstanceBinary_tiles, List.mem_map] at hk
      exact hk
    let f : ℕ → Tile Γ := fun k ↦ (hex k).choose
    have hf_mem : ∀ k : ℕ, f k ∈ P.tiles := fun k ↦ (hex k).choose_spec.1
    have hf_eq : ∀ k : ℕ, encodeTileBinary alpha (f k) = g k := fun k ↦ (hex k).choose_spec.2
    have hcomp_eq :
        topWord (fun k ↦ encodeTileBinary alpha (f k)) =
          botWord (fun k ↦ encodeTileBinary alpha (f k)) := by
      have hfun : (fun k ↦ encodeTileBinary alpha (f k)) = g := funext hf_eq
      rw [hfun, hg_eq]
    have hidx : ∀ m : ℕ, alpha.idxOf (topWord f m) = alpha.idxOf (botWord f m) := by
      refine wordSeqAt_encodeSymBinary_injective
        (fun m ↦ alpha.idxOf (topWord f m)) (fun m ↦ alpha.idxOf (botWord f m)) fun n ↦ ?_
      have hn := congr_fun hcomp_eq n
      rw [topWord_apply, botWord_apply] at hn
      have htop_flat := wordSeqAt_flatMap_eq (fun k ↦ (f k).top) (fun k ↦ (f k).top_ne_nil)
        (fun s ↦ encodeSymBinary (alpha.idxOf s)) (fun s ↦ encodeSymBinary_ne_nil _) n
      have hbot_flat := wordSeqAt_flatMap_eq (fun k ↦ (f k).bot) (fun k ↦ (f k).bot_ne_nil)
        (fun s ↦ encodeSymBinary (alpha.idxOf s)) (fun s ↦ encodeSymBinary_ne_nil _) n
      have htop_eval :
          wordSeqAt (fun k ↦ (encodeTileBinary alpha (f k)).top)
              (fun k ↦ (encodeTileBinary alpha (f k)).top_ne_nil) n 0 =
            wordSeqAt (fun m ↦ encodeSymBinary (alpha.idxOf (topWord f m)))
              (fun _ ↦ encodeSymBinary_ne_nil _) n 0 :=
        htop_flat
      have hbot_eval :
          wordSeqAt (fun k ↦ (encodeTileBinary alpha (f k)).bot)
              (fun k ↦ (encodeTileBinary alpha (f k)).bot_ne_nil) n 0 =
            wordSeqAt (fun m ↦ encodeSymBinary (alpha.idxOf (botWord f m)))
              (fun _ ↦ encodeSymBinary_ne_nil _) n 0 :=
        hbot_flat
      exact htop_eval.symm.trans (hn.trans hbot_eval)
    refine ⟨f, hf_mem, funext fun m ↦ ?_⟩
    have htop_m : topWord f m ∈ alpha := topWord_mem_instanceAlphabet hf_mem m
    have hbot_m : botWord f m ∈ alpha := botWord_mem_instanceAlphabet hf_mem m
    have hlt_top : alpha.idxOf (topWord f m) < alpha.length := List.idxOf_lt_length_iff.mpr htop_m
    have hlt_bot : alpha.idxOf (botWord f m) < alpha.length := List.idxOf_lt_length_iff.mpr hbot_m
    have hg1 : alpha[alpha.idxOf (topWord f m)]'hlt_top = topWord f m := List.getElem_idxOf hlt_top
    have hg2 : alpha[alpha.idxOf (botWord f m)]'hlt_bot = botWord f m := List.getElem_idxOf hlt_bot
    rw [← hg1, ← hg2]
    congr 1
    exact hidx m
  · rintro ⟨f, hf_mem, hf_eq⟩
    refine ⟨fun k ↦ encodeTileBinary alpha (f k), fun k ↦ ?_, funext fun n ↦ ?_⟩
    · rw [encodeInstanceBinary_tiles]
      exact List.mem_map_of_mem (hf_mem k)
    · rw [topWord_apply, botWord_apply]
      have htop_flat := wordSeqAt_flatMap_eq (fun k ↦ (f k).top) (fun k ↦ (f k).top_ne_nil)
        (fun s ↦ encodeSymBinary (alpha.idxOf s)) (fun s ↦ encodeSymBinary_ne_nil _) n
      have hbot_flat := wordSeqAt_flatMap_eq (fun k ↦ (f k).bot) (fun k ↦ (f k).bot_ne_nil)
        (fun s ↦ encodeSymBinary (alpha.idxOf s)) (fun s ↦ encodeSymBinary_ne_nil _) n
      have htop_eval :
          wordSeqAt (fun k ↦ (encodeTileBinary alpha (f k)).top)
              (fun k ↦ (encodeTileBinary alpha (f k)).top_ne_nil) n 0 =
            wordSeqAt (fun m ↦ encodeSymBinary (alpha.idxOf (topWord f m)))
              (fun _ ↦ encodeSymBinary_ne_nil _) n 0 :=
        htop_flat
      have hbot_eval :
          wordSeqAt (fun k ↦ (encodeTileBinary alpha (f k)).bot)
              (fun k ↦ (encodeTileBinary alpha (f k)).bot_ne_nil) n 0 =
            wordSeqAt (fun m ↦ encodeSymBinary (alpha.idxOf (botWord f m)))
              (fun _ ↦ encodeSymBinary_ne_nil _) n 0 :=
        hbot_flat
      rw [htop_eval, hbot_eval, hf_eq]

private lemma primrec_encodeSymBinary : Primrec encodeSymBinary := by
  have hrep : Primrec (fun n : ℕ ↦ List.replicate n (1 : Fin 2)) :=
    (Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const 1) Primrec.snd).to₂).of_eq
      fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, ih]
  exact (Primrec.list_cons.comp (Primrec.const 0)
    (hrep.comp (Primrec.succ.comp Primrec.id))).of_eq fun _ ↦ rfl

private lemma primrec_list_dedup {Γ : Type*} [Primcodable Γ] [DecidableEq Γ] :
    Primrec (@List.dedup Γ _) := by
  have hmem : PrimrecPred (fun p : Γ × List Γ ↦ p.1 ∈ p.2) := by
    have hrel := PrimrecRel.exists_mem_list (Primrec.eq (α := Γ))
    exact (hrel.comp Primrec.snd Primrec.fst).of_eq fun p ↦ by simp
  exact (Primrec.list_rec Primrec.id (Primrec.const [])
    (Primrec.ite
      (hmem.comp (Primrec.pair
        (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec₂.comp Primrec.list_cons
        (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
    fun l ↦ by
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a ∈ l
        · rw [List.dedup_cons_of_mem ha]
          simpa [ha] using ih
        · rw [List.dedup_cons_of_notMem ha]
          simpa [ha] using ih

private lemma primrec_tile_top {Γ : Type*} [Primcodable Γ] :
    Primrec (fun t : Tile Γ ↦ t.top) := by
  have heq : Primrec (Tile.equivProdList Γ) := Primrec.of_equiv
  exact (Primrec.list_cons.comp
    (Primrec.fst.comp (Primrec.fst.comp heq))
    (Primrec.snd.comp (Primrec.fst.comp heq))).of_eq fun t ↦ List.cons_head_tail t.top_ne_nil

private lemma primrec_tile_bot {Γ : Type*} [Primcodable Γ] :
    Primrec (fun t : Tile Γ ↦ t.bot) := by
  have heq : Primrec (Tile.equivProdList Γ) := Primrec.of_equiv
  exact (Primrec.list_cons.comp
    (Primrec.fst.comp (Primrec.snd.comp heq))
    (Primrec.snd.comp (Primrec.snd.comp heq))).of_eq fun t ↦ List.cons_head_tail t.bot_ne_nil

private lemma primrec_instance_tiles {Γ : Type*} [Primcodable Γ] :
    Primrec (fun P : Instance Γ ↦ P.tiles) :=
  Primrec.of_equiv

private lemma primrec_instanceAlphabet {Γ : Type*} [Primcodable Γ] [DecidableEq Γ] :
    Primrec (instanceAlphabet (Γ := Γ)) :=
  primrec_list_dedup.comp <|
    Primrec.list_flatMap primrec_instance_tiles
      (Primrec.list_append.comp
        (primrec_tile_top.comp Primrec.snd)
        (primrec_tile_bot.comp Primrec.snd)).to₂

private lemma primrec₂_encodeWordBinary {Γ : Type*} [Primcodable Γ] [DecidableEq Γ] :
    Primrec₂ (encodeWordBinary (Γ := Γ)) :=
  Primrec.list_flatMap Primrec.snd
    (primrec_encodeSymBinary.comp
      (Primrec₂.comp Primrec.list_idxOf
        Primrec.snd (Primrec.fst.comp Primrec.fst))).to₂

private lemma equivProdList_encodeTileBinary {Γ : Type*} [DecidableEq Γ]
    (alpha : List Γ) (t : Tile Γ) :
    Tile.equivProdList (Fin 2) (encodeTileBinary alpha t) =
      (((encodeWordBinary alpha t.top).headI, (encodeWordBinary alpha t.top).tail),
        ((encodeWordBinary alpha t.bot).headI, (encodeWordBinary alpha t.bot).tail)) := by
  have h1 : ∀ (l : List (Fin 2)) (hl : l ≠ []), l.head hl = l.headI := by
    intro l hl
    rcases List.exists_cons_of_ne_nil hl with ⟨x, xs, rfl⟩
    rfl
  exact Prod.ext
    (Prod.ext (h1 _ _) rfl)
    (Prod.ext (h1 _ _) rfl)

private lemma primrec₂_encodeTileBinary {Γ : Type*} [Primcodable Γ] [DecidableEq Γ] :
    Primrec₂ (encodeTileBinary (Γ := Γ)) := by
  refine (Primrec.of_equiv_iff (Tile.equivProdList (Fin 2))).1 ?_
  have htop : Primrec (fun p : List Γ × Tile Γ ↦ encodeWordBinary p.1 p.2.top) :=
    primrec₂_encodeWordBinary.comp Primrec.fst (primrec_tile_top.comp Primrec.snd)
  have hbot : Primrec (fun p : List Γ × Tile Γ ↦ encodeWordBinary p.1 p.2.bot) :=
    primrec₂_encodeWordBinary.comp Primrec.fst (primrec_tile_bot.comp Primrec.snd)
  exact (Primrec.pair
    (Primrec.pair (Primrec.list_headI.comp htop) (Primrec.list_tail.comp htop))
    (Primrec.pair (Primrec.list_headI.comp hbot) (Primrec.list_tail.comp hbot))).of_eq
    fun p ↦ (equivProdList_encodeTileBinary p.1 p.2).symm

/-- Binary alphabet encoding `PaperLib.PostCorrespondence.encodeInstanceBinary` is primitive
recursive over any primitive-codable decidable alphabet. -/
theorem primrec_encodeInstanceBinary {Γ : Type*} [Primcodable Γ] [DecidableEq Γ] :
    Primrec (encodeInstanceBinary (Γ := Γ)) := by
  refine (Primrec.of_equiv_iff (Instance.equivList (Fin 2))).1 ?_
  exact Primrec.list_map primrec_instance_tiles
    (primrec₂_encodeTileBinary.comp (primrec_instanceAlphabet.comp Primrec.fst) Primrec.snd).to₂

end BinaryEncoding

section TM0Restriction

/-- Restrict a `Turing.TM0.Machine` supported on a finite state set `S` to a `TM0` machine on
the subtype `↥S`. -/
@[expose] def restrictTM0 {Γ Λ : Type*} [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (ss : Turing.TM0.Supports M ↑S) :
    let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
    Turing.TM0.Machine Γ ↥S :=
  let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
  fun q a ↦
    match h : M q.1 a with
    | none => none
    | some (q', s) => some (⟨q', ss.2 h q.2⟩, s)

private lemma restrictTM0_eq_none {Γ Λ : Type*} [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (ss : Turing.TM0.Supports M ↑S)
    (q : ↥S) (a : Γ) (h : M q.1 a = none) :
    restrictTM0 M S ss q a = none := by
  dsimp only [restrictTM0]
  split
  · rfl
  · next q' s heq =>
    rw [h] at heq
    cases heq

private lemma restrictTM0_eq_some {Γ Λ : Type*} [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (ss : Turing.TM0.Supports M ↑S)
    (q : ↥S) (a : Γ) {q' : Λ} {s : Turing.TM0.Stmt Γ} (h : M q.1 a = some (q', s)) :
    ∃ hq' : q' ∈ S, restrictTM0 M S ss q a = some (⟨q', hq'⟩, s) := by
  refine ⟨ss.2 h q.2, ?_⟩
  dsimp only [restrictTM0]
  split
  · next heq =>
    rw [h] at heq
    cases heq
  · next q'' s'' heq =>
    rw [h] at heq
    injection heq with hpair
    injection hpair with hq_eq hs_eq
    subst hq_eq hs_eq
    rfl

/-- Restricting a supported `TM0` machine to its finite state subtype `↥S` preserves the
halting domain on every input. -/
theorem tm0_eval_restrictTM0_dom {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ) (ss : Turing.TM0.Supports M ↑S)
    (input : List Γ) :
    let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
    (Turing.TM0.eval (restrictTM0 M S ss) input).Dom ↔ (Turing.TM0.eval M input).Dom := by
  dsimp only
  let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
  let trCfg : Turing.TM0.Cfg Γ ↥S → Turing.TM0.Cfg Γ Λ := fun c ↦ ⟨c.q.1, c.Tape⟩
  have hresp : StateTransition.Respects
      (Turing.TM0.step (restrictTM0 M S ss)) (Turing.TM0.step M)
      (fun c₁ c₂ ↦ trCfg c₁ = c₂) := by
    refine StateTransition.fun_respects.2 fun ⟨⟨q, hq⟩, T⟩ ↦ ?_
    rcases h : M q T.1 with - | ⟨q', s⟩
    · simp only [Turing.TM0.step, restrictTM0_eq_none M S ss ⟨q, hq⟩ T.1 h,
        Option.map_none, StateTransition.FRespects, trCfg, h]
    · obtain ⟨hq', hreq⟩ := restrictTM0_eq_some M S ss ⟨q, hq⟩ T.1 h
      simp only [Turing.TM0.step, hreq, Option.map_some, StateTransition.FRespects, trCfg]
      refine Relation.TransGen.single ?_
      change (M q T.1).map _ = some _
      rw [h]
      rfl
  have hinit : trCfg (Turing.TM0.init input) = Turing.TM0.init input := rfl
  have hdom := StateTransition.tr_eval_dom hresp hinit
  change (StateTransition.eval (Turing.TM0.step M) (Turing.TM0.init input)).Dom ↔
    (StateTransition.eval (Turing.TM0.step (restrictTM0 M S ss)) (Turing.TM0.init input)).Dom
    at hdom
  simpa [Turing.TM0.eval] using hdom.symm

end TM0Restriction

section UniversalReduction

private def univCodeFn (p : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code p.unpair.1).eval p.unpair.2

private lemma partrec_univCodeFn : Partrec univCodeFn :=
  Partrec₂.comp Nat.Partrec.Code.eval_part
    ((Computable.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair).to_comp)
    (Primrec.snd.comp Primrec.unpair).to_comp

private noncomputable def univToPartrecCode : Turing.ToPartrec.Code :=
  (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 partrec_univCodeFn)).choose

private lemma eval_univToPartrecCode (v : List.Vector ℕ 1) :
    univToPartrecCode.eval v.1 = pure <$> univCodeFn v.head :=
  (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 partrec_univCodeFn)).choose_spec v

private def mapTM2Stmt {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) :
    Turing.TM2.Stmt Γ Λ₁ σ → Turing.TM2.Stmt Γ Λ₂ σ
  | .push k g q => .push k g (mapTM2Stmt f q)
  | .peek k g q => .peek k g (mapTM2Stmt f q)
  | .pop k g q => .pop k g (mapTM2Stmt f q)
  | .load g q => .load g (mapTM2Stmt f q)
  | .branch p q₁ q₂ => .branch p (mapTM2Stmt f q₁) (mapTM2Stmt f q₂)
  | .goto l => .goto (fun v ↦ f (l v))
  | .halt => .halt

private def mapTM2Cfg {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) :
    Turing.TM2.Cfg Γ Λ₁ σ → Turing.TM2.Cfg Γ Λ₂ σ
  | ⟨l, v, S⟩ => ⟨l.map f, v, S⟩

private lemma mapTM2Stmt_supportsStmt {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    [DecidableEq Λ₂] (f : Λ₁ → Λ₂) {S : Finset Λ₁} {q : Turing.TM2.Stmt Γ Λ₁ σ}
    (hq : Turing.TM2.SupportsStmt S q) :
    Turing.TM2.SupportsStmt (S.image f) (mapTM2Stmt f q) := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hq
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | goto l => exact fun v ↦ Finset.mem_image_of_mem f (hq v)
  | halt => trivial

private lemma supportsStmt_mono_tm2 {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {S₁ S₂ : Finset Λ} (hsub : S₁ ⊆ S₂) {q : Turing.TM2.Stmt Γ Λ σ}
    (hq : Turing.TM2.SupportsStmt S₁ q) :
    Turing.TM2.SupportsStmt S₂ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hq
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | goto l => exact fun v ↦ hsub (hq v)
  | halt => trivial

private lemma stepAux_mapTM2Stmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (q : Turing.TM2.Stmt Γ Λ₁ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (mapTM2Stmt f q) v S = mapTM2Cfg f (Turing.TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih =>
    simp only [mapTM2Stmt, Turing.TM2.stepAux]
    exact ih v _
  | peek _ _ _ ih =>
    simp only [mapTM2Stmt, Turing.TM2.stepAux]
    exact ih _ S
  | pop _ _ _ ih =>
    simp only [mapTM2Stmt, Turing.TM2.stepAux]
    exact ih _ _
  | load _ _ ih =>
    simp only [mapTM2Stmt, Turing.TM2.stepAux]
    exact ih _ S
  | branch p _ _ ih₁ ih₂ =>
    simp only [mapTM2Stmt, Turing.TM2.stepAux]
    cases p v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ => rfl
  | halt => rfl

private noncomputable def univTM2 :
    Option Turing.PartrecToTM2.Λ' →
      Turing.TM2.Stmt (fun _ : Turing.PartrecToTM2.K' ↦ Turing.PartrecToTM2.Γ')
        (Option Turing.PartrecToTM2.Λ') (Option Turing.PartrecToTM2.Γ')
  | none =>
    .load (fun _ ↦ none)
      (.goto (fun _ ↦ some (Turing.PartrecToTM2.trNormal univToPartrecCode .halt)))
  | some q => mapTM2Stmt some (Turing.PartrecToTM2.tr q)

private noncomputable def univTM2Supp : Finset (Option Turing.PartrecToTM2.Λ') := by
  classical
  exact insert none ((Turing.PartrecToTM2.codeSupp univToPartrecCode .halt).image some)

private lemma univTM2_supports : Turing.TM2.Supports univTM2 univTM2Supp := by
  classical
  unfold univTM2Supp
  refine ⟨Finset.mem_insert_self _ _, fun l hl ↦ ?_⟩
  rcases Finset.mem_insert.mp hl with rfl | hl
  · intro _
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image_of_mem some ?_
    exact Turing.PartrecToTM2.codeSupp_self _ _ (Turing.PartrecToTM2.trStmts₁_self _)
  · rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    have hsup := Turing.PartrecToTM2.codeSupp_supports (Finset.Subset.refl _) q hq
    have himg := mapTM2Stmt_supportsStmt some hsup
    exact supportsStmt_mono_tm2 (Finset.subset_insert _ _) himg

private lemma univTM2_eval_dom (v : List ℕ) :
    (Turing.TM2.eval univTM2 .main (Turing.PartrecToTM2.trList v)).Dom ↔
      (univToPartrecCode.eval v).Dom := by
  have hk_eq : Function.update (fun _ : Turing.PartrecToTM2.K' ↦ []) .main
      (Turing.PartrecToTM2.trList v) =
      Turing.PartrecToTM2.K'.elim (Turing.PartrecToTM2.trList v) [] [] [] := by
    funext k
    cases k <;> rfl
  have hstep1 :
      Turing.TM2.step univTM2 (Turing.TM2.init .main (Turing.PartrecToTM2.trList v)) =
        some (mapTM2Cfg some (Turing.PartrecToTM2.init univToPartrecCode v)) := by
    rw [Turing.TM2.init, hk_eq]
    rfl
  have hresp : StateTransition.Respects
      (Turing.TM2.step Turing.PartrecToTM2.tr) (Turing.TM2.step univTM2)
      (fun c₁ c₂ ↦ mapTM2Cfg some c₁ = c₂) := by
    refine StateTransition.fun_respects.2 fun ⟨l, var, S⟩ ↦ ?_
    rcases l with - | q
    · rfl
    · refine Relation.TransGen.single ?_
      change some (Turing.TM2.stepAux (mapTM2Stmt some (Turing.PartrecToTM2.tr q)) var S) =
        some (mapTM2Cfg some (Turing.TM2.stepAux (Turing.PartrecToTM2.tr q) var S))
      exact congrArg some (stepAux_mapTM2Stmt some (Turing.PartrecToTM2.tr q) var S)
  have hreach := StateTransition.reaches_eval (Relation.ReflTransGen.single hstep1)
  have hdom_map := StateTransition.tr_eval_dom hresp
    (rfl : mapTM2Cfg some (Turing.PartrecToTM2.init univToPartrecCode v) =
      mapTM2Cfg some (Turing.PartrecToTM2.init univToPartrecCode v))
  have htr := Turing.PartrecToTM2.tr_eval univToPartrecCode v
  have h1 : (Turing.TM2.eval univTM2 .main (Turing.PartrecToTM2.trList v)).Dom ↔
      (StateTransition.eval (Turing.TM2.step univTM2)
        (Turing.TM2.init .main (Turing.PartrecToTM2.trList v))).Dom := by
    simp [Turing.TM2.eval]
  rw [h1, hreach, hdom_map, htr]
  simp

private def kEquivFin4 : Turing.PartrecToTM2.K' ≃ Fin 4 where
  toFun
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  invFun
    | 0 => .main
    | 1 => .rev
    | 2 => .aux
    | 3 => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

private instance instFintypePartrecK' : Fintype Turing.PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4) kEquivFin4.symm

private def gammaEquivFin4 : Turing.PartrecToTM2.Γ' ≃ Fin 4 where
  toFun
    | .consₗ => 0
    | .cons => 1
    | .bit0 => 2
    | .bit1 => 3
  invFun
    | 0 => .consₗ
    | 1 => .cons
    | 2 => .bit0
    | 3 => .bit1
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

private instance instPrimcodablePartrecΓ' : Primcodable Turing.PartrecToTM2.Γ' :=
  Primcodable.ofEquiv (Fin 4) gammaEquivFin4

private instance instPrimcodableKFunOptionΓ' :
    Primcodable (Turing.PartrecToTM2.K' → Option Turing.PartrecToTM2.Γ') :=
  Primcodable.ofEquiv (Fin 4 → Option Turing.PartrecToTM2.Γ') (Equiv.piCongrLeft' _ kEquivFin4)

private abbrev UnivTM0Γ :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')

private def univTM0ΓEquiv :
    UnivTM0Γ ≃ Bool × (Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ' ×
      Option Turing.PartrecToTM2.Γ' × Option Turing.PartrecToTM2.Γ') where
  toFun x := (x.1, (x.2 .main, x.2 .rev, x.2 .aux, x.2 .stack))
  invFun y := (y.1, fun k ↦ match k with
    | .main => y.2.1
    | .rev => y.2.2.1
    | .aux => y.2.2.2.1
    | .stack => y.2.2.2.2)
  left_inv x := by
    rcases x with ⟨b, f⟩
    exact Prod.ext rfl (funext fun k ↦ by cases k <;> rfl)
  right_inv y := by
    rcases y with ⟨b, ⟨a₁, a₂, a₃, a₄⟩⟩
    rfl

private instance instDecidableEqUnivTM0Γ : DecidableEq UnivTM0Γ :=
  univTM0ΓEquiv.decidableEq

private instance instPrimcodableUnivTM0Γ : Primcodable UnivTM0Γ :=
  Primcodable.prod

private abbrev UnivTM1State :=
  Turing.TM2to1.Λ' Turing.PartrecToTM2.K' (fun _ ↦ Turing.PartrecToTM2.Γ')
    (Option Turing.PartrecToTM2.Λ') (Option Turing.PartrecToTM2.Γ')

private noncomputable def univTM1 :
    UnivTM1State → Turing.TM1.Stmt UnivTM0Γ UnivTM1State (Option Turing.PartrecToTM2.Γ') :=
  Turing.TM2to1.tr univTM2

private noncomputable def univTM1Supp : Finset UnivTM1State :=
  Turing.TM2to1.trSupp univTM2 univTM2Supp

private lemma univTM1_supports : Turing.TM1.Supports univTM1 univTM1Supp :=
  Turing.TM2to1.tr_supports univTM2 univTM2_supports

private abbrev UnivTM0RawState :=
  Turing.TM1to0.Λ' univTM1

private noncomputable def univTM0Raw : Turing.TM0.Machine UnivTM0Γ UnivTM0RawState :=
  Turing.TM1to0.tr univTM1

private noncomputable def univTM0Supp : Finset UnivTM0RawState :=
  Turing.TM1to0.trStmts univTM1 univTM1Supp

private lemma univTM0Raw_supports : Turing.TM0.Supports univTM0Raw ↑univTM0Supp :=
  Turing.TM1to0.tr_supports univTM1 univTM1_supports

private noncomputable instance instInhabitedUnivTM0State : Inhabited ↥univTM0Supp :=
  ⟨⟨default, univTM0Raw_supports.1⟩⟩

private noncomputable instance instDecidableEqUnivTM0State : DecidableEq ↥univTM0Supp := by
  classical
  exact inferInstance

private noncomputable instance instPrimcodableUnivTM0State : Primcodable ↥univTM0Supp := by
  classical
  exact Primcodable.ofEquiv (Fin (Fintype.card ↥univTM0Supp)) (Fintype.equivFin ↥univTM0Supp)

private noncomputable def univTM0Machine : Turing.TM0.Machine UnivTM0Γ ↥univTM0Supp :=
  restrictTM0 univTM0Raw univTM0Supp univTM0Raw_supports

private def univInputList (q : Nat.Partrec.Code × ℕ) : List UnivTM0Γ :=
  Turing.TM2to1.trInit .main
    (Turing.PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])

/-- Explicit computable reduction mapping a code-input pair `(c, x) : Nat.Partrec.Code × ℕ` to an
$\omega$PCP instance over $\mathrm{Fin}\,2$ that admits an $\omega$-solution if and only if
`c` diverges on `x`. -/
noncomputable def codeToOmegaPCP (q : Nat.Partrec.Code × ℕ) : Instance (Fin 2) :=
  encodeInstanceBinary (tm0ToOmegaPCP univTM0Machine (univInputList q))

private lemma codeToOmegaPCP_eq (q : Nat.Partrec.Code × ℕ) :
    codeToOmegaPCP q = encodeInstanceBinary (tm0ToOmegaPCP univTM0Machine (univInputList q)) := by
  rfl

/-- Correctness of the universal reduction: `codeToOmegaPCP (c, x)` has an $\omega$-solution
if and only if `c` does not halt on `x`. -/
theorem hasOmegaSolution_codeToOmegaPCP_iff (q : Nat.Partrec.Code × ℕ) :
    (codeToOmegaPCP q).HasOmegaSolution ↔ ¬ (q.1.eval q.2).Dom := by
  let inp := univInputList q
  have h1 : (codeToOmegaPCP q).HasOmegaSolution ↔
      (tm0ToOmegaPCP univTM0Machine inp).HasOmegaSolution := by
    rw [codeToOmegaPCP_eq]
    exact hasOmegaSolution_encodeInstanceBinary_iff _
  have h2 : (tm0ToOmegaPCP univTM0Machine inp).HasOmegaSolution ↔
      ¬ (Turing.TM0.eval univTM0Machine inp).Dom :=
    hasOmegaSolution_tm0ToOmegaPCP_iff univTM0Machine inp
  have h3 : (Turing.TM0.eval univTM0Machine inp).Dom ↔ (Turing.TM0.eval univTM0Raw inp).Dom :=
    tm0_eval_restrictTM0_dom univTM0Raw univTM0Supp univTM0Raw_supports inp
  have h4 : (Turing.TM0.eval univTM0Raw inp).Dom ↔ (Turing.TM1.eval univTM1 inp).Dom := by
    change (Turing.TM0.eval (Turing.TM1to0.tr univTM1) inp).Dom ↔ _
    rw [Turing.TM1to0.tr_eval univTM1 inp]
  have h5 : (Turing.TM1.eval univTM1 inp).Dom ↔
      (Turing.TM2.eval univTM2 .main
        (Turing.PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])).Dom :=
    Turing.TM2to1.tr_eval_dom univTM2 .main _
  have h6 : (Turing.TM2.eval univTM2 .main
        (Turing.PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])).Dom ↔
      (univToPartrecCode.eval [Nat.pair (Encodable.encode q.1) q.2]).Dom :=
    univTM2_eval_dom [Nat.pair (Encodable.encode q.1) q.2]
  let v : List.Vector ℕ 1 := ⟨[Nat.pair (Encodable.encode q.1) q.2], rfl⟩
  have h7 : (univToPartrecCode.eval [Nat.pair (Encodable.encode q.1) q.2]).Dom ↔
      (q.1.eval q.2).Dom := by
    have hv := eval_univToPartrecCode v
    change (univToPartrecCode.eval v.1).Dom ↔ (q.1.eval q.2).Dom
    rw [hv]
    change ((Denumerable.ofNat Nat.Partrec.Code
      (Nat.unpair (Nat.pair (Encodable.encode q.1) q.2)).1).eval
      (Nat.unpair (Nat.pair (Encodable.encode q.1) q.2)).2).Dom ↔ (q.1.eval q.2).Dom
    rw [Nat.unpair_pair, Denumerable.ofNat_encode]
  rw [h1, h2, h3, h4, h5, h6, h7]

private def succBits : List Turing.PartrecToTM2.Γ' → List Turing.PartrecToTM2.Γ'
  | [] => [.bit1]
  | .bit0 :: xs => .bit1 :: xs
  | .bit1 :: xs => .bit0 :: succBits xs
  | _ :: xs => xs

private lemma trPosNum_succ (a : PosNum) :
    Turing.PartrecToTM2.trPosNum a.succ = succBits (Turing.PartrecToTM2.trPosNum a) := by
  induction a with
  | one => rfl
  | bit0 m => rfl
  | bit1 m ih =>
    simp [PosNum.succ, Turing.PartrecToTM2.trPosNum, succBits, ih]

private lemma trNat_succ (n : ℕ) :
    Turing.PartrecToTM2.trNat (n + 1) = succBits (Turing.PartrecToTM2.trNat n) := by
  simp only [Turing.PartrecToTM2.trNat, Nat.cast_succ, Num.add_one]
  rcases (n : Num) with - | a
  · rfl
  · exact trPosNum_succ a

private lemma primrec_trNat : Primrec Turing.PartrecToTM2.trNat := by
  have hsucc : Primrec succBits := by
    let x := Primrec.fst.comp
      (Primrec.snd (α := List Turing.PartrecToTM2.Γ')
        (β := Turing.PartrecToTM2.Γ' × List Turing.PartrecToTM2.Γ' ×
          List Turing.PartrecToTM2.Γ'))
    let xs := Primrec.fst.comp
      (Primrec.snd.comp
        (Primrec.snd (α := List Turing.PartrecToTM2.Γ')
          (β := Turing.PartrecToTM2.Γ' × List Turing.PartrecToTM2.Γ' ×
            List Turing.PartrecToTM2.Γ')))
    let ih := Primrec.snd.comp
      (Primrec.snd.comp
        (Primrec.snd (α := List Turing.PartrecToTM2.Γ')
          (β := Turing.PartrecToTM2.Γ' × List Turing.PartrecToTM2.Γ' ×
            List Turing.PartrecToTM2.Γ')))
    refine (Primrec.list_rec Primrec.id (Primrec.const [.bit1])
      (Primrec.nat_casesOn (Primrec.encode.comp x)
        xs
        (Primrec.nat_casesOn Primrec.snd
          (xs.comp Primrec.fst)
          (Primrec.nat_casesOn Primrec.snd
            (Primrec₂.comp Primrec.list_cons
              (Primrec.const Turing.PartrecToTM2.Γ'.bit1)
              (xs.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec₂.comp Primrec.list_cons
              (Primrec.const Turing.PartrecToTM2.Γ'.bit0)
              (ih.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂).to₂).to₂).of_eq
      fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons c cs ih_l =>
      dsimp only [id]
      cases c <;> try rfl
      exact congrArg (Turing.PartrecToTM2.Γ'.bit0 :: ·) ih_l
  exact (Primrec.nat_rec₁ [] (hsucc.comp Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with
    | zero => exact Turing.PartrecToTM2.trNat_zero.symm
    | succ n ih => rw [trNat_succ, ← ih]

private lemma primrec_univInputList : Primrec univInputList := by
  have hpair : Primrec (fun q : Nat.Partrec.Code × ℕ ↦ Nat.pair (Encodable.encode q.1) q.2) :=
    Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd
  have htrList : Primrec (fun n : ℕ ↦ Turing.PartrecToTM2.trList [n]) :=
    (Primrec.list_append.comp primrec_trNat (Primrec.const [.cons])).of_eq fun _ ↦ rfl
  let elemFn : Turing.PartrecToTM2.Γ' → UnivTM0Γ :=
    fun a ↦ (false, Function.update (fun _ ↦ none) .main (some a))
  have helem : Primrec elemFn := by
    refine (Primrec.nat_casesOn (Primrec.encode (α := Turing.PartrecToTM2.Γ'))
      (Primrec.const (elemFn .consₗ))
      (Primrec.nat_casesOn Primrec.snd
        (Primrec.const (elemFn .cons))
        (Primrec.nat_casesOn Primrec.snd
          (Primrec.const (elemFn .bit0))
          (Primrec.const (elemFn .bit1)).to₂).to₂).to₂).of_eq fun a ↦ ?_
    cases a <;> rfl
  have hL' : Primrec (fun l : List Turing.PartrecToTM2.Γ' ↦ l.reverse.map elemFn) :=
    Primrec.list_map Primrec.list_reverse (helem.comp Primrec.snd).to₂
  have hsnd : Primrec (fun x : UnivTM0Γ ↦ x.2) :=
    Primrec.snd
  have htrInit : Primrec (Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
      (Γ := fun _ ↦ Turing.PartrecToTM2.Γ') .main) :=
    (Primrec₂.comp Primrec.list_cons
      (Primrec.pair (Primrec.const true) (hsnd.comp (Primrec.list_headI.comp hL')))
      (Primrec.list_tail.comp hL')).of_eq fun _ ↦ rfl
  exact htrInit.comp (htrList.comp hpair)

private lemma equivProdList_tm0StartTile (input : List UnivTM0Γ) :
    Tile.equivProdList (TM0PCPSym UnivTM0Γ ↥univTM0Supp) (tm0StartTile input) =
      ((.init,
          [.leftMarker false, .cell false default, .head false default input.headI] ++
            (input.tail ++ [default]).map (.cell false) ++ [.rightMarker false]),
        (.init, [])) :=
  rfl

private lemma primrec_tm0StartTile :
    Primrec (tm0StartTile (Γ := UnivTM0Γ) (Λ := ↥univTM0Supp)) := by
  refine (Primrec.of_equiv_iff (Tile.equivProdList (TM0PCPSym UnivTM0Γ ↥univTM0Supp))).1 ?_
  have heq_sym : Primrec (TM0PCPSym.equivSum UnivTM0Γ ↥univTM0Supp).symm := Primrec.of_equiv_symm
  have hhead_sym : Primrec (fun a : UnivTM0Γ ↦
      (TM0PCPSym.head false (default : ↥univTM0Supp) a)) :=
    (heq_sym.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp (Primrec.pair (Primrec.const false)
        (Primrec.pair (Primrec.const default) Primrec.id))))))).of_eq fun _ ↦ rfl
  have hcell_sym : Primrec (fun a : UnivTM0Γ ↦
      (TM0PCPSym.cell (Λ := ↥univTM0Supp) false a)) :=
    (heq_sym.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInl.comp (Primrec.pair (Primrec.const false) Primrec.id)))))).of_eq fun _ ↦ rfl
  let lm : TM0PCPSym UnivTM0Γ ↥univTM0Supp := TM0PCPSym.leftMarker false
  let cd : TM0PCPSym UnivTM0Γ ↥univTM0Supp := TM0PCPSym.cell false default
  let rm : TM0PCPSym UnivTM0Γ ↥univTM0Supp := TM0PCPSym.rightMarker false
  have hmid : Primrec (fun input : List UnivTM0Γ ↦
      [lm, cd, TM0PCPSym.head false (default : ↥univTM0Supp) input.headI]) :=
    Primrec₂.comp Primrec.list_cons (Primrec.const lm)
      (Primrec₂.comp Primrec.list_cons (Primrec.const cd)
        (Primrec₂.comp Primrec.list_cons (hhead_sym.comp Primrec.list_headI)
          (Primrec.const [])))
  have hright : Primrec (fun input : List UnivTM0Γ ↦
      ((input.tail ++ [default]).map (TM0PCPSym.cell (Λ := ↥univTM0Supp) false))) :=
    Primrec.list_map
      (Primrec.list_append.comp Primrec.list_tail (Primrec.const [default]))
      (hcell_sym.comp Primrec.snd).to₂
  have htop_tail : Primrec (fun input : List UnivTM0Γ ↦
      [lm, cd, TM0PCPSym.head false (default : ↥univTM0Supp) input.headI] ++
        (input.tail ++ [default]).map (TM0PCPSym.cell false) ++ [rm]) :=
    Primrec.list_append.comp (Primrec.list_append.comp hmid hright) (Primrec.const [rm])
  exact (Primrec.pair
    (Primrec.pair (Primrec.const .init) htop_tail)
    (Primrec.const (.init, []))).of_eq fun input ↦ (equivProdList_tm0StartTile input).symm

/-- The universal reduction `PaperLib.PostCorrespondence.codeToOmegaPCP` is computable. -/
theorem computable_codeToOmegaPCP : Computable codeToOmegaPCP := by
  have htm0 : Primrec (fun q : Nat.Partrec.Code × ℕ ↦
      tm0ToOmegaPCP univTM0Machine (univInputList q)) := by
    refine (Primrec.of_equiv_iff
      (Instance.equivList (TM0PCPSym UnivTM0Γ ↥univTM0Supp))).1 ?_
    exact (Primrec₂.comp Primrec.list_cons
      (primrec_tm0StartTile.comp primrec_univInputList)
      (Primrec.const (tm0StepTiles univTM0Machine))).of_eq fun _ ↦ rfl
  have henc := (primrec_encodeInstanceBinary (Γ := TM0PCPSym UnivTM0Γ ↥univTM0Supp)).comp htm0
  exact henc.to_comp.of_eq fun q ↦ (codeToOmegaPCP_eq q).symm

/-- The paired halting set `Nat.Partrec.Code.pairedHaltingSet` is many-one reducible to the
complement of $\omega$PCP solvability over $\mathrm{Fin}\,2$. -/
theorem manyOneReducible_pairedHaltingSet_not_hasOmegaSolution :
    ManyOneReducible
      (fun q : Nat.Partrec.Code × ℕ ↦ q ∈ Nat.Partrec.Code.pairedHaltingSet)
      (fun P : Instance (Fin 2) ↦ ¬ P.HasOmegaSolution) :=
  ⟨codeToOmegaPCP, computable_codeToOmegaPCP, fun q ↦ by
    dsimp only
    rw [Nat.Partrec.Code.mem_pairedHaltingSet, hasOmegaSolution_codeToOmegaPCP_iff]
    exact not_not.symm⟩

/-- The self-halting set `Nat.Partrec.Code.haltingSet` is many-one reducible to the complement
of $\omega$PCP solvability over $\mathrm{Fin}\,2$. -/
theorem manyOneReducible_haltingSet_not_hasOmegaSolution :
    ManyOneReducible
      (fun c : Nat.Partrec.Code ↦ c ∈ Nat.Partrec.Code.haltingSet)
      (fun P : Instance (Fin 2) ↦ ¬ P.HasOmegaSolution) :=
  Nat.Partrec.Code.oneOneEquiv_haltingSet_pairedHaltingSet.1.to_many_one.trans
    manyOneReducible_pairedHaltingSet_not_hasOmegaSolution

/-- The complement of `Nat.Partrec.Code.pairedHaltingSet` is many-one reducible to $\omega$PCP
solvability over $\mathrm{Fin}\,2$. -/
theorem manyOneReducible_compl_pairedHaltingSet_hasOmegaSolution :
    ManyOneReducible
      (fun q : Nat.Partrec.Code × ℕ ↦ q ∉ Nat.Partrec.Code.pairedHaltingSet)
      (fun P : Instance (Fin 2) ↦ P.HasOmegaSolution) :=
  ⟨codeToOmegaPCP, computable_codeToOmegaPCP, fun q ↦ by
    dsimp only
    rw [Nat.Partrec.Code.mem_pairedHaltingSet, hasOmegaSolution_codeToOmegaPCP_iff]⟩

/-- The complement of `Nat.Partrec.Code.haltingSet` is many-one reducible to $\omega$PCP
solvability over $\mathrm{Fin}\,2$. -/
theorem manyOneReducible_compl_haltingSet_hasOmegaSolution :
    ManyOneReducible
      (fun c : Nat.Partrec.Code ↦ c ∉ Nat.Partrec.Code.haltingSet)
      (fun P : Instance (Fin 2) ↦ P.HasOmegaSolution) :=
  Nat.Partrec.Code.oneOneEquiv_haltingSet_pairedHaltingSet.1.to_many_one.compl.trans
    manyOneReducible_compl_pairedHaltingSet_hasOmegaSolution

/-- **Undecidability of $\omega$PCP over $\mathrm{Fin}\,2$**: the $\omega$-Post Correspondence
Problem over a binary alphabet is not computable (`ComputablePred`). -/
theorem not_computablePred_hasOmegaSolution :
    ¬ ComputablePred (fun P : Instance (Fin 2) ↦ P.HasOmegaSolution) := by
  intro hcomp
  exact Nat.Partrec.Code.isOneOneComplete_haltingSet.isManyOneComplete.not_computablePred <|
    ComputablePred.computable_of_manyOneReducible
      manyOneReducible_haltingSet_not_hasOmegaSolution hcomp.not

/-- **Non-Semi-Decidability of $\omega$PCP over $\mathrm{Fin}\,2$**: the $\omega$-Post
Correspondence Problem over a binary alphabet is not computably enumerable (`REPred`). -/
theorem not_rePred_hasOmegaSolution :
    ¬ REPred (fun P : Instance (Fin 2) ↦ P.HasOmegaSolution) := by
  intro hre
  have hcompl := manyOneReducible_haltingSet_not_hasOmegaSolution.compl
  have hre_not : REPred (fun c : Nat.Partrec.Code ↦ ¬ c ∈ Nat.Partrec.Code.haltingSet) := by
    refine REPred.of_manyOneReducible hcompl ?_
    exact hre.of_eq fun P ↦ not_not.symm
  exact Nat.Partrec.Code.isOneOneComplete_haltingSet.isManyOneComplete.not_rePred_not hre_not

end UniversalReduction

end PaperLib.PostCorrespondence
