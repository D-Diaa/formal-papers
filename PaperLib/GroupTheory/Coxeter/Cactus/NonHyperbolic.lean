module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.GroupTheory.Coxeter.Cactus.Basic

import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Non-Hyperbolicity of Higher-Degree Cactus Groups and Low-Degree Hyperbolicity

Proves that `PaperLib.CactusGroup n` ($J_n$), `PaperLib.PureCactusGroup n` ($PJ_n$), and
`PaperLib.CactusOneIndexedGroup n` fail to be word-hyperbolic (`TauCeti.IsWordHyperbolicGroup`)
for every $n \ge 5$, while witnessing that all three groups are word-hyperbolic for $n \le 3$
(with `PaperLib.PureCactusGroup 3 ≃* Multiplicative ℤ`).

For $n \ge 5$ we construct the (under standard Lean axioms) wreath representation
`PaperLib.CactusGroup.tripleActionHom` on `PaperLib.CactusGroup.OrderedTriple n × ℤ`, prove
uniform bounded displacement (`PaperLib.CactusGroup.exists_tripleAction_shift_bound`), and exhibit
commuting elements $g = s_{0,1} s_{1,2}$ and $w = s_{0,3} s_{1,4} s_{0,4} s_{0,2} s_{3,4}$ with
$g^3, w \in PJ_n$ translating $((0, 1, 2), 0)$ by $-6m$ and $((0, 3, 4), 0)$ by $-3k$ under
$(g^3)^m w^k$. The homomorphism $(m, k) \mapsto (g^3)^m w^k$ gives a bi-Lipschitz ($C = 0$)
quasi-isometric embedding of the non-hyperbolic flat `Multiplicative (ℤ × ℤ)` into any Cayley
word metric of $J_n$ or $PJ_n$, contradicting
`TauCeti.not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding`.

## Main definitions

- `PaperLib.CactusGroup.OrderedTriple`, `PaperLib.CactusGroup.OrderedTriple.mkOfLt`,
  `PaperLib.CactusGroup.OrderedTriple.toFinset`, `PaperLib.CactusGroup.OrderedTriple.revTriple`,
  `PaperLib.CactusGroup.OrderedTriple.tripleOp`, `PaperLib.CactusGroup.OrderedTriple.genPerm`,
  `PaperLib.CactusGroup.tripleActionHom`: wreath action on $3$-subsets with $\mathbb{Z}$-valued
  affine cocycle.
- `PaperLib.CactusGroup.flatGenA`, `PaperLib.CactusGroup.flatGenB`: commuting flat generators
  $g, w$ for $n \ge 5$.
- `PaperLib.CactusGroup.posThree`, `PaperLib.PureCactusGroup.threeMulEquiv`: affine position map
  on $J_3$ and explicit isomorphism $PJ_3 \simeq \mathbb{Z}$.

## Main results

- `PaperLib.CactusGroup.exists_tripleAction_shift_bound`: uniform bounded displacement for the
  ordered-triple wreath action.
- `PaperLib.CactusGroup.commute_flatGenA_flatGenB`,
  `PaperLib.CactusGroup.flatGenA_pow_three_mem_pure`, `PaperLib.CactusGroup.flatGenB_mem_pure`:
  commutativity and pure cactus membership ($g^3, w \in PJ_n$) for $n \ge 5$.
- `PaperLib.CactusGroup.not_isWordHyperbolicGroup_of_five_le`,
  `PaperLib.PureCactusGroup.not_isWordHyperbolicGroup_of_five_le`,
  `PaperLib.CactusOneIndexedGroup.not_isWordHyperbolicGroup_of_five_le`: non-hyperbolicity for
  $n \ge 5$.
- `PaperLib.CactusGroup.isWordHyperbolicGroup_of_le_two`,
  `PaperLib.PureCactusGroup.isWordHyperbolicGroup_of_le_two`,
  `PaperLib.CactusOneIndexedGroup.isWordHyperbolicGroup_of_le_two`,
  `PaperLib.CactusGroup.isWordHyperbolicGroup_three`,
  `PaperLib.PureCactusGroup.isWordHyperbolicGroup_three`,
  `PaperLib.CactusOneIndexedGroup.isWordHyperbolicGroup_three`: low-degree hyperbolicity
  ($n \le 3$).

## References

- M. W. Davis, T. Januszkiewicz, and R. Scott, *Fundamental groups of blow-ups*, Adv. Math.
  **177** (2003), 115–179, `doi:10.1016/s0001-8708(03)00075-6`.
- A. Henriques and J. Kamnitzer, *Crystals and coboundary categories*, Duke Math. J. **132**
  (2006), 191–216, `doi:10.1215/s0012-7094-06-13221-0`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  `doi:10.1007/978-3-662-12494-9`.
- M. W. Davis, *The Geometry and Topology of Coxeter Groups*, Springer, 2025 (orig. 2008),
  `doi:10.1007/978-3-031-91303-7`.
-/

public section

namespace PaperLib

open scoped Pointwise

/-! ### The `OrderedTriple n × ℤ` wreath action of `CactusGroup n` -/

namespace CactusGroup

/-- A strictly increasing $3$-element subset $\{a < b < c\} \subseteq \mathrm{Fin}\;n$. -/
@[ext] structure OrderedTriple (n : ℕ) where
  /-- Smallest element $a$ of the triple. -/
  fst : Fin n
  /-- Middle element $b$ of the triple. -/
  snd : Fin n
  /-- Largest element $c$ of the triple. -/
  trd : Fin n
  /-- Strict ordering $a < b$. -/
  fst_lt_snd : fst < snd
  /-- Strict ordering $b < c$. -/
  snd_lt_trd : snd < trd
  deriving DecidableEq

namespace OrderedTriple
variable {n : ℕ}

/-- Construct an `OrderedTriple n` from natural numbers $a < b < c < n$. -/
@[expose] def mkOfLt (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) : OrderedTriple n :=
  ⟨⟨a, (hab.trans hbc).trans hcn⟩, ⟨b, hbc.trans hcn⟩, ⟨c, hcn⟩, hab, hbc⟩

lemma mkOfLt_def (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) :
    mkOfLt a b c hab hbc hcn =
    ⟨⟨a, (hab.trans hbc).trans hcn⟩, ⟨b, hbc.trans hcn⟩, ⟨c, hcn⟩, hab, hbc⟩ := rfl

@[simp, grind =] lemma mkOfLt_fst_val (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) :
    (mkOfLt a b c hab hbc hcn).fst.val = a := rfl

@[simp, grind =] lemma mkOfLt_snd_val (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) :
    (mkOfLt a b c hab hbc hcn).snd.val = b := rfl

@[simp, grind =] lemma mkOfLt_trd_val (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) :
    (mkOfLt a b c hab hbc hcn).trd.val = c := rfl

/-- The underlying $3$-element finite set $\{a, b, c\} \subseteq \mathrm{Fin}\;n$. -/
@[expose] def toFinset (T : OrderedTriple n) : Finset (Fin n) := {T.fst, T.snd, T.trd}

lemma toFinset_def (T : OrderedTriple n) : T.toFinset = {T.fst, T.snd, T.trd} := rfl

@[simp, grind =] lemma mem_toFinset_iff (T : OrderedTriple n) (x : Fin n) :
    x ∈ T.toFinset ↔ x = T.fst ∨ x = T.snd ∨ x = T.trd := by simp [toFinset_def]

lemma toFinset_injective : Function.Injective (toFinset (n := n)) := by
  rintro ⟨a₁, b₁, c₁, h1a, h1b⟩ ⟨a₂, b₂, c₂, h2a, h2b⟩ h
  have hm : ∀ x,
      (x = a₁ ∨ x = b₁ ∨ x = c₁) ↔ (x = a₂ ∨ x = b₂ ∨ x = c₂) := fun x ↦ by
    simpa only [mem_toFinset_iff] using Finset.ext_iff.mp h x
  have h1 := (hm a₁).mp (.inl rfl); have h2 := (hm a₂).mpr (.inl rfl)
  have h3 := (hm b₁).mp (.inr (.inl rfl)); have h4 := (hm c₁).mp (.inr (.inr rfl))
  have h5 := (hm c₂).mpr (.inr (.inr rfl))
  have : a₁.val < b₁.val := h1a; have : b₁.val < c₁.val := h1b
  have : a₂.val < b₂.val := h2a; have : b₂.val < c₂.val := h2b
  simp only [Fin.ext_iff] at h1 h2 h3 h4 h5
  refine OrderedTriple.ext (Fin.ext ?_) (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega

lemma reflect_lt_reflect_of_mem {I : CactusInterval n} {x y : Fin n}
    (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) : I.reflect y < I.reflect x := by
  change (I.reflect y).val < (I.reflect x).val
  rw [CactusInterval.reflect_val_of_mem hy, CactusInterval.reflect_val_of_mem hx]
  simp only [CactusInterval.mem_iff, Fin.le_def] at hx hy; have : x.val < y.val := hxy; omega

lemma reflect_lt_of_not_mem_gt {I : CactusInterval n} {x y : Fin n}
    (hx : x ∈ I) (hy : y ∉ I) (hxy : x < y) : I.reflect x < y := by
  have hm := (I.reflect_mem_iff x).mpr hx
  simp only [CactusInterval.mem_iff, Fin.le_def, not_and_or, not_le] at hx hy hm
  have : x.val < y.val := hxy; change (I.reflect x).val < y.val; omega

lemma lt_reflect_of_not_mem_lt {I : CactusInterval n} {x y : Fin n}
    (hx : x ∉ I) (hy : y ∈ I) (hxy : x < y) : x < I.reflect y := by
  have hm := (I.reflect_mem_iff y).mpr hy
  simp only [CactusInterval.mem_iff, Fin.le_def, not_and_or, not_le] at hx hy hm
  have : x.val < y.val := hxy; change x.val < (I.reflect y).val; omega

lemma reflect_lt_reflect_of_not_both {I : CactusInterval n} {x y : Fin n}
    (hxy : x < y) (h : ¬ (x ∈ I ∧ y ∈ I)) : I.reflect x < I.reflect y := by
  by_cases hx : x ∈ I
  · have hy : y ∉ I := fun hy ↦ h ⟨hx, hy⟩
    rw [CactusInterval.reflect_of_not_mem hy]; exact reflect_lt_of_not_mem_gt hx hy hxy
  · rw [CactusInterval.reflect_of_not_mem hx]; by_cases hy : y ∈ I
    · exact lt_reflect_of_not_mem_lt hx hy hxy
    · rw [CactusInterval.reflect_of_not_mem hy]; exact hxy

/-- Action of a strand-reversal generator $s_I$ on `OrderedTriple n`: reflects $\{a, b, c\}$ via
`I.reflect` and re-sorts into strictly increasing order. -/
@[expose] def revTriple (I : CactusInterval n) (T : OrderedTriple n) : OrderedTriple n :=
  if h1 : T.fst ∈ I ∧ T.snd ∈ I ∧ T.trd ∈ I then
    ⟨I.reflect T.trd, I.reflect T.snd, I.reflect T.fst,
      reflect_lt_reflect_of_mem h1.2.1 h1.2.2 T.snd_lt_trd,
      reflect_lt_reflect_of_mem h1.1 h1.2.1 T.fst_lt_snd⟩
  else if h2 : T.fst ∈ I ∧ T.snd ∈ I then
    ⟨I.reflect T.snd, I.reflect T.fst, T.trd,
      reflect_lt_reflect_of_mem h2.1 h2.2 T.fst_lt_snd,
      reflect_lt_of_not_mem_gt h2.1 (fun hc ↦ h1 ⟨h2.1, h2.2, hc⟩)
        (T.fst_lt_snd.trans T.snd_lt_trd)⟩
  else if h3 : T.snd ∈ I ∧ T.trd ∈ I then
    ⟨T.fst, I.reflect T.trd, I.reflect T.snd,
      lt_reflect_of_not_mem_lt (fun ha ↦ h1 ⟨ha, h3.1, h3.2⟩) h3.2
        (T.fst_lt_snd.trans T.snd_lt_trd),
      reflect_lt_reflect_of_mem h3.1 h3.2 T.snd_lt_trd⟩
  else
    ⟨I.reflect T.fst, I.reflect T.snd, I.reflect T.trd,
      reflect_lt_reflect_of_not_both T.fst_lt_snd h2,
      reflect_lt_reflect_of_not_both T.snd_lt_trd h3⟩

lemma toFinset_revTriple (I : CactusInterval n) (T : OrderedTriple n) :
    (revTriple I T).toFinset = T.toFinset.map I.reversalPerm.toEmbedding := by
  ext x; simp only [mem_toFinset_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    CactusInterval.reversalPerm_apply, or_and_right, exists_or, exists_eq_left]
  dsimp only [revTriple]; split_ifs with h1 h2 h3
  · simp [eq_comm]; tauto
  · have hc : T.trd ∉ I := fun hc ↦ h1 ⟨h2.1, h2.2, hc⟩
    simp only [CactusInterval.reflect_of_not_mem hc, eq_comm]; tauto
  · have ha : T.fst ∉ I := fun ha ↦ h1 ⟨ha, h3.1, h3.2⟩
    simp only [CactusInterval.reflect_of_not_mem ha, eq_comm]; tauto
  · simp [eq_comm]

private lemma toFinset_revTriple_comp (I J : CactusInterval n) (T : OrderedTriple n) :
    (revTriple I (revTriple J T)).toFinset =
      T.toFinset.map (I.reversalPerm * J.reversalPerm).toEmbedding := by
  rw [toFinset_revTriple, toFinset_revTriple, Finset.map_map]; rfl

@[simp, grind =] lemma revTriple_revTriple (I : CactusInterval n) (T : OrderedTriple n) :
    revTriple I (revTriple I T) = T := by
  apply toFinset_injective; rw [toFinset_revTriple_comp, CactusInterval.reversalPerm_mul_self]
  ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]

lemma revTriple_comm_of_isDisjoint {I J : CactusInterval n} (h : I.IsDisjoint J)
    (T : OrderedTriple n) : revTriple I (revTriple J T) = revTriple J (revTriple I T) :=
  toFinset_injective <| by
    rw [toFinset_revTriple_comp, toFinset_revTriple_comp,
      CactusInterval.reversalPerm_comm_of_isDisjoint h]

lemma revTriple_conj {I J : CactusInterval n} (h : J ≤ I) (T : OrderedTriple n) :
    revTriple I (revTriple J (revTriple I T)) = revTriple (I.conjInterval J h) T :=
  toFinset_injective <| by
    rw [toFinset_revTriple_comp, toFinset_revTriple, Finset.map_map, toFinset_revTriple]
    exact congrArg T.toFinset.map (Function.Embedding.ext fun x ↦
      DFunLike.congr_fun (CactusInterval.reversalPerm_conj h) x)

/-- Integer-valued affine cocycle encoding the action of $J_3$ on each triple:
$1 - z$ when all three indices lie in $I$, $-z$ when only the first two lie in $I$,
$2 - z$ when only the last two lie in $I$, and $z$ otherwise. -/
@[expose] def tripleOp (I : CactusInterval n) (T : OrderedTriple n) (z : ℤ) : ℤ :=
  if T.fst ∈ I ∧ T.snd ∈ I ∧ T.trd ∈ I then 1 - z
  else if T.fst ∈ I ∧ T.snd ∈ I then -z
  else if T.snd ∈ I ∧ T.trd ∈ I then 2 - z else z

lemma tripleOp_def (I : CactusInterval n) (T : OrderedTriple n) (z : ℤ) :
    tripleOp I T z = if T.fst ∈ I ∧ T.snd ∈ I ∧ T.trd ∈ I then 1 - z
      else if T.fst ∈ I ∧ T.snd ∈ I then -z
      else if T.snd ∈ I ∧ T.trd ∈ I then 2 - z else z := rfl

lemma abs_tripleOp_le (I : CactusInterval n) (T : OrderedTriple n) (z : ℤ) :
    |tripleOp I T z| ≤ |z| + 2 := by
  rw [tripleOp_def]; split_ifs <;> rw [abs_le] <;>
    constructor <;> linarith [neg_abs_le z, le_abs_self z]

private lemma mem_revTriple_of_const {I J : CactusInterval n}
    (hr : ∀ x, J.reflect x ∈ I ↔ x ∈ I)
    (hc : ∀ x y, x ∈ J → y ∈ J → (x ∈ I ↔ y ∈ I)) (T : OrderedTriple n) :
    ((revTriple J T).fst ∈ I ↔ T.fst ∈ I) ∧ ((revTriple J T).snd ∈ I ↔ T.snd ∈ I) ∧
    ((revTriple J T).trd ∈ I ↔ T.trd ∈ I) := by
  dsimp only [revTriple]; split_ifs with h1 h2 h3
  · exact ⟨(hr _).trans (hc _ _ h1.2.2 h1.1), hr _, (hr _).trans (hc _ _ h1.1 h1.2.2)⟩
  · exact ⟨(hr _).trans (hc _ _ h2.2 h2.1), (hr _).trans (hc _ _ h2.1 h2.2), .rfl⟩
  · exact ⟨.rfl, (hr _).trans (hc _ _ h3.2 h3.1), (hr _).trans (hc _ _ h3.1 h3.2)⟩
  · exact ⟨hr _, hr _, hr _⟩

private lemma mem_revTriple_self (I : CactusInterval n) (T : OrderedTriple n) :
    ((revTriple I T).fst ∈ I ↔ T.fst ∈ I) ∧
    ((revTriple I T).snd ∈ I ↔ T.snd ∈ I) ∧ ((revTriple I T).trd ∈ I ↔ T.trd ∈ I) :=
  mem_revTriple_of_const I.reflect_mem_iff (fun _ _ hx hy ↦ by simp [hx, hy]) T

lemma tripleOp_invol (I : CactusInterval n) (T : OrderedTriple n) (z : ℤ) :
    tripleOp I (revTriple I T) (tripleOp I T z) = z := by
  obtain ⟨hf, hs, ht⟩ := mem_revTriple_self I T
  simp only [tripleOp_def, hf, hs, ht]; split_ifs <;> omega

lemma tripleOp_comm_of_isDisjoint {I J : CactusInterval n} (h : I.IsDisjoint J)
    (T : OrderedTriple n) (z : ℤ) :
    tripleOp I (revTriple J T) (tripleOp J T z) = tripleOp J (revTriple I T) (tripleOp I T z) := by
  have hmem : ∀ {A B : CactusInterval n}, A.IsDisjoint B →
      ((revTriple B T).fst ∈ A ↔ T.fst ∈ A) ∧
      ((revTriple B T).snd ∈ A ↔ T.snd ∈ A) ∧
      ((revTriple B T).trd ∈ A ↔ T.trd ∈ A) := fun {A B} hd ↦
    have hn : ∀ {x}, x ∈ B → x ∉ A := fun hx hA ↦
      CactusInterval.isDisjoint_iff_forall_not_mem.mp hd _ ⟨hA, hx⟩
    mem_revTriple_of_const (fun x ↦ by
        by_cases hx : x ∈ B
        · exact iff_of_false (hn ((B.reflect_mem_iff x).mpr hx)) (hn hx)
        · rw [CactusInterval.reflect_of_not_mem hx])
      (fun _ _ hx hy ↦ iff_of_false (hn hx) (hn hy)) T
  obtain ⟨hf1, hs1, ht1⟩ := hmem h; obtain ⟨hf2, hs2, ht2⟩ := hmem h.symm
  simp only [tripleOp_def, hf1, hs1, ht1, hf2, hs2, ht2]
  by_cases hIb : T.snd ∈ I
  · simp [show T.snd ∉ J from fun hJ ↦
      CactusInterval.isDisjoint_iff_forall_not_mem.mp h T.snd ⟨hIb, hJ⟩]
  · simp [hIb]

lemma tripleOp_conj {I J : CactusInterval n} (h : J ≤ I) (T : OrderedTriple n) (z : ℤ) :
    tripleOp I (revTriple J (revTriple I T)) (tripleOp J (revTriple I T) (tripleOp I T z)) =
      tripleOp (I.conjInterval J h) T z := by
  set K := I.conjInterval J h; have hK : K ≤ I := CactusInterval.conjInterval_le h
  obtain ⟨hfJ, hsJ, htJ⟩ := mem_revTriple_of_const (I := I) (J := J)
    (fun x ↦ by
      by_cases hx : x ∈ J
      · exact iff_of_true (CactusInterval.mem_of_le h ((J.reflect_mem_iff x).mpr hx))
          (CactusInterval.mem_of_le h hx)
      · rw [CactusInterval.reflect_of_not_mem hx])
    (fun _ _ hx hy ↦ iff_of_true (CactusInterval.mem_of_le h hx) (CactusInterval.mem_of_le h hy))
    (revTriple I T)
  obtain ⟨hfI, hsI, htI⟩ := mem_revTriple_self I T
  have hmemK : ∀ x : Fin n, I.reflect x ∈ J ↔ x ∈ K :=
    fun x ↦ (CactusInterval.mem_conjInterval_iff h x).symm
  simp only [tripleOp_def, hfJ, hsJ, htJ, hfI, hsI, htI]
  by_cases hbI : T.snd ∈ I
  · by_cases haI : T.fst ∈ I <;> by_cases hcI : T.trd ∈ I
    · simp only [revTriple, haI, hbI, hcI, and_self, ↓reduceDIte, ↓reduceIte, hmemK]
      by_cases ha : T.fst ∈ K <;> by_cases hb : T.snd ∈ K <;> by_cases hc : T.trd ∈ K <;>
        simp [ha, hb, hc] <;> omega
    · have hcJ : T.trd ∉ J := fun hc ↦ hcI (CactusInterval.mem_of_le h hc)
      have hcK : T.trd ∉ K := fun hc ↦ hcI (CactusInterval.mem_of_le hK hc)
      simp only [revTriple, haI, hbI, hcI, hcJ, hcK, and_false, and_self,
        ↓reduceDIte, ↓reduceIte, hmemK]
      by_cases ha : T.fst ∈ K <;> by_cases hb : T.snd ∈ K <;> simp [ha, hb]
    · have haJ : T.fst ∉ J := fun ha ↦ haI (CactusInterval.mem_of_le h ha)
      have haK : T.fst ∉ K := fun ha ↦ haI (CactusInterval.mem_of_le hK ha)
      simp only [revTriple, haI, hbI, hcI, haJ, haK, false_and, and_self,
        ↓reduceDIte, ↓reduceIte, hmemK]
      by_cases hb : T.snd ∈ K <;> by_cases hc : T.trd ∈ K <;> simp [hb, hc]
    · have haJ : (revTriple I T).fst ∉ J := fun h' ↦
        haI (hfI.mp (CactusInterval.mem_of_le h h'))
      have hcJ : (revTriple I T).trd ∉ J := fun h' ↦
        hcI (htI.mp (CactusInterval.mem_of_le h h'))
      have haK : T.fst ∉ K := fun h' ↦ haI (CactusInterval.mem_of_le hK h')
      have hcK : T.trd ∉ K := fun h' ↦ hcI (CactusInterval.mem_of_le hK h')
      simp only [haI, hcI, haJ, hcJ, haK, hcK, false_and, and_false, ↓reduceIte]
  · have hbJ : (revTriple I T).snd ∉ J := fun h' ↦ hbI (hsI.mp (CactusInterval.mem_of_le h h'))
    have hbK : T.snd ∉ K := fun h' ↦ hbI (CactusInterval.mem_of_le hK h')
    simp only [hbI, hbJ, hbK, false_and, and_false, ↓reduceIte]

/-- Generator involution on `OrderedTriple n × ℤ` associated to `I : CactusInterval n`. -/
@[expose] def genPerm (I : CactusInterval n) : Equiv.Perm (OrderedTriple n × ℤ) where
  toFun p := (revTriple I p.1, tripleOp I p.1 p.2)
  invFun p := (revTriple I p.1, tripleOp I p.1 p.2)
  left_inv p := Prod.ext (revTriple_revTriple I p.1) (tripleOp_invol I p.1 p.2)
  right_inv p := Prod.ext (revTriple_revTriple I p.1) (tripleOp_invol I p.1 p.2)

lemma genPerm_def (I : CactusInterval n) (p : OrderedTriple n × ℤ) :
    genPerm I p = (revTriple I p.1, tripleOp I p.1 p.2) := rfl

@[simp, grind =] lemma genPerm_apply (I : CactusInterval n) (T : OrderedTriple n) (z : ℤ) :
    genPerm I (T, z) = (revTriple I T, tripleOp I T z) := rfl

lemma genPerm_mul_self (I : CactusInterval n) : genPerm I * genPerm I = 1 :=
  Equiv.ext fun ⟨T, z⟩ ↦ Prod.ext (revTriple_revTriple I T) (tripleOp_invol I T z)

lemma genPerm_comm_of_isDisjoint {I J : CactusInterval n} (h : I.IsDisjoint J) :
    genPerm I * genPerm J = genPerm J * genPerm I :=
  Equiv.ext fun ⟨T, z⟩ ↦
    Prod.ext (revTriple_comm_of_isDisjoint h T) (tripleOp_comm_of_isDisjoint h T z)

lemma genPerm_conj {I J : CactusInterval n} (h : J ≤ I) :
    genPerm I * genPerm J = genPerm (I.conjInterval J h) * genPerm I := by
  apply Equiv.ext; rintro ⟨T, z⟩; simp only [Equiv.Perm.mul_apply, genPerm_apply]
  have h1 := revTriple_conj h (revTriple I T)
  have h2 := tripleOp_conj h (revTriple I T) (tripleOp I T z)
  rw [revTriple_revTriple] at h1 h2; rw [tripleOp_invol] at h2; exact Prod.ext h1 h2

end OrderedTriple

/-- Wreath-product representation `CactusGroup n →* Equiv.Perm (OrderedTriple n × ℤ)` combining
interval reversals on $3$-subsets with the affine dihedral $J_3$ cocycle on $\mathbb{Z}$. -/
@[expose] def tripleActionHom (n : ℕ) : CactusGroup n →* Equiv.Perm (OrderedTriple n × ℤ) :=
  lift OrderedTriple.genPerm OrderedTriple.genPerm_mul_self
    (fun _ _ h ↦ OrderedTriple.genPerm_comm_of_isDisjoint h)
    (fun _ _ h ↦ OrderedTriple.genPerm_conj h)

@[simp, grind =] lemma tripleActionHom_gen {n : ℕ} (I : CactusInterval n) :
    tripleActionHom n (gen I) = OrderedTriple.genPerm I := lift_gen _ _ _ _ I

/-- Every element $x \in J_n$ shifts the $\mathbb{Z}$-coordinate of `tripleActionHom` by at most
a uniform constant $C \in \mathbb{N}$ independent of the triple and fiber coordinate. -/
theorem exists_tripleAction_shift_bound {n : ℕ} (x : CactusGroup n) :
    ∃ C : ℕ, ∀ (T : OrderedTriple n) (z : ℤ),
      |(tripleActionHom n x (T, z)).2| ≤ |z| + (C : ℤ) := by
  suffices h : ∃ C : ℕ,
      (∀ T z, |(tripleActionHom n x (T, z)).2| ≤ |z| + (C : ℤ)) ∧
      (∀ T z, |(tripleActionHom n x⁻¹ (T, z)).2| ≤ |z| + (C : ℤ)) from
    ⟨h.choose, h.choose_spec.1⟩
  have hx : x ∈ Subgroup.closure (Set.range (gen (n := n))) := by
    rw [closure_range_gen n]; trivial
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨I, rfl⟩ := hy
    refine ⟨2, fun T z ↦ ?_, fun T z ↦ ?_⟩
    · simpa [tripleActionHom_gen] using OrderedTriple.abs_tripleOp_le I T z
    · rw [gen_inv]; simpa [tripleActionHom_gen] using OrderedTriple.abs_tripleOp_le I T z
  | one => exact ⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨Ca, ha1, ha2⟩ := iha; obtain ⟨Cb, hb1, hb2⟩ := ihb
    refine ⟨Ca + Cb, fun T z ↦ ?_, fun T z ↦ ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply]
      have := ha1 (tripleActionHom n b (T, z)).1 (tripleActionHom n b (T, z)).2
      have := hb1 T z; push_cast; linarith
    · rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]
      have := hb2 (tripleActionHom n a⁻¹ (T, z)).1 (tripleActionHom n a⁻¹ (T, z)).2
      have := ha2 T z; push_cast; linarith
  | inv a _ iha =>
    obtain ⟨Ca, ha1, ha2⟩ := iha; exact ⟨Ca, ha2, by simpa only [inv_inv] using ha1⟩

/-! ### Commuting flat generators $g, w$ for $n \ge 5$ -/

section FlatGenerators
variable {n : ℕ}

/-- First commuting flat generator $g = s_{0,1} s_{1,2} \in J_n$ ($n \ge 5$). -/
@[expose] def flatGenA (hn : 5 ≤ n) : CactusGroup n :=
  gen (CactusInterval.mkOfLt 0 1 (by omega) (by omega)) *
  gen (CactusInterval.mkOfLt 1 2 (by omega) (by omega))

/-- Second commuting flat generator $w = s_{0,3} s_{1,4} s_{0,4} s_{0,2} s_{3,4} \in PJ_n$
($n \ge 5$). -/
@[expose] def flatGenB (hn : 5 ≤ n) : CactusGroup n :=
  gen (CactusInterval.mkOfLt 0 3 (by omega) (by omega)) *
  gen (CactusInterval.mkOfLt 1 4 (by omega) (by omega)) *
  gen (CactusInterval.mkOfLt 0 4 (by omega) (by omega)) *
  gen (CactusInterval.mkOfLt 0 2 (by omega) (by omega)) *
  gen (CactusInterval.mkOfLt 3 4 (by omega) (by omega))

lemma flatGenA_def (hn : 5 ≤ n) : flatGenA hn =
    gen (CactusInterval.mkOfLt 0 1 (by omega) (by omega)) *
    gen (CactusInterval.mkOfLt 1 2 (by omega) (by omega)) := rfl

lemma flatGenB_def (hn : 5 ≤ n) : flatGenB hn =
    gen (CactusInterval.mkOfLt 0 3 (by omega) (by omega)) *
    gen (CactusInterval.mkOfLt 1 4 (by omega) (by omega)) *
    gen (CactusInterval.mkOfLt 0 4 (by omega) (by omega)) *
    gen (CactusInterval.mkOfLt 0 2 (by omega) (by omega)) *
    gen (CactusInterval.mkOfLt 3 4 (by omega) (by omega)) := rfl

private lemma gen_mul_conj_eq (p q r s r' s' : ℕ)
    (hpq : p < q := by omega) (hrs : r < s := by omega) (hr's' : r' < s' := by omega)
    (hqn : q < n := by omega) (hsn : s < n := by omega) (hs'n : s' < n := by omega)
    (hle : p ≤ r ∧ s ≤ q := by omega) (h1 : p + q - s = r' := by omega)
    (h2 : p + q - r = s' := by omega) :
    gen (CactusInterval.mkOfLt p q hpq hqn) * gen (CactusInterval.mkOfLt r s hrs hsn) =
      gen (CactusInterval.mkOfLt r' s' hr's' hs'n) * gen (CactusInterval.mkOfLt p q hpq hqn) := by
  have hsub : CactusInterval.mkOfLt r s hrs hsn ≤ CactusInterval.mkOfLt p q hpq hqn := hle
  have heq : (CactusInterval.mkOfLt p q hpq hqn).conjInterval
      (CactusInterval.mkOfLt r s hrs hsn) hsub = CactusInterval.mkOfLt r' s' hr's' hs'n := by
    apply CactusInterval.ext <;> apply Fin.ext <;>
      simp [CactusInterval.conjInterval_left_val, CactusInterval.conjInterval_right_val, h1, h2]
  simpa [heq] using gen_mul_eq_conj_mul_gen hsub

/-- The elements $g = s_{0,1} s_{1,2}$ and $w = s_{0,3} s_{1,4} s_{0,4} s_{0,2} s_{3,4}$ commute
in `CactusGroup n` for every $n \ge 5$. -/
theorem commute_flatGenA_flatGenB (hn : 5 ≤ n) : Commute (flatGenA hn) (flatGenB hn) := by
  have hc01 : Commute (gen (CactusInterval.mkOfLt 0 1 (by omega) (by omega))) (flatGenB hn) := by
    have hd : (CactusInterval.mkOfLt (n := n) 0 1 (by omega) (by omega)).IsDisjoint
        (CactusInterval.mkOfLt 3 4 (by omega) (by omega)) := .inl (by change 1 < 3; omega)
    symm; dsimp only [Commute, SemiconjBy, flatGenB]; simp only [mul_assoc]
    rw [← gen_mul_comm_of_isDisjoint hd, ← mul_assoc (gen (CactusInterval.mkOfLt 0 2 _ _)),
      gen_mul_conj_eq (n := n) 0 2 0 1 1 2, mul_assoc,
      ← mul_assoc (gen (CactusInterval.mkOfLt 0 4 _ _)),
      gen_mul_conj_eq (n := n) 0 4 1 2 2 3, mul_assoc,
      ← mul_assoc (gen (CactusInterval.mkOfLt 1 4 _ _)),
      gen_mul_conj_eq (n := n) 1 4 2 3 2 3, mul_assoc,
      ← mul_assoc (gen (CactusInterval.mkOfLt 0 3 _ _)),
      gen_mul_conj_eq (n := n) 0 3 2 3 0 1, mul_assoc]
  have hc12 : Commute (gen (CactusInterval.mkOfLt 1 2 (by omega) (by omega))) (flatGenB hn) := by
    have hd : (CactusInterval.mkOfLt (n := n) 1 2 (by omega) (by omega)).IsDisjoint
        (CactusInterval.mkOfLt 3 4 (by omega) (by omega)) := .inl (by change 2 < 3; omega)
    symm; dsimp only [Commute, SemiconjBy, flatGenB]; simp only [mul_assoc]
    rw [← gen_mul_comm_of_isDisjoint hd, ← mul_assoc (gen (CactusInterval.mkOfLt 0 2 _ _)),
      gen_mul_conj_eq (n := n) 0 2 1 2 0 1, mul_assoc,
      ← mul_assoc (gen (CactusInterval.mkOfLt 0 4 _ _)),
      gen_mul_conj_eq (n := n) 0 4 0 1 3 4, mul_assoc,
      ← mul_assoc (gen (CactusInterval.mkOfLt 1 4 _ _)),
      gen_mul_conj_eq (n := n) 1 4 3 4 1 2, mul_assoc,
      ← mul_assoc (gen (CactusInterval.mkOfLt 0 3 _ _)),
      gen_mul_conj_eq (n := n) 0 3 1 2 1 2, mul_assoc]
  exact hc01.mul_left hc12

private lemma reflect_mkOfLt_val (p q : ℕ) (hpq : p < q) (hqn : q < n) (x : Fin n) :
    ((CactusInterval.mkOfLt p q hpq hqn).reflect x).val =
      if p ≤ x.val ∧ x.val ≤ q then p + q - x.val else x.val := by
  by_cases hx : x ∈ CactusInterval.mkOfLt p q hpq hqn
  · have hc : p ≤ x.val ∧ x.val ≤ q := hx
    rw [CactusInterval.reflect_val_of_mem hx, ite_eq_left hc]; rfl
  · have hc : ¬ (p ≤ x.val ∧ x.val ≤ q) := hx
    rw [CactusInterval.reflect_of_not_mem hx, ite_eq_right hc]

/-- The cube $(s_{0,1} s_{1,2})^3$ belongs to `PureCactusGroup n` for every $n \ge 5$. -/
theorem flatGenA_pow_three_mem_pure (hn : 5 ≤ n) : flatGenA hn ^ 3 ∈ PureCactusGroup n := by
  rw [PureCactusGroup.mem_iff, pow_three]; apply Equiv.ext; intro x; apply Fin.ext
  have hstep : ∀ y : Fin n, (permHom (flatGenA hn) y).val =
      if y.val = 0 then 1 else if y.val = 1 then 2 else if y.val = 2 then 0 else y.val := by
    intro y; simp only [flatGenA, map_mul, permHom_gen, Equiv.Perm.mul_apply,
      CactusInterval.reversalPerm_apply, reflect_mkOfLt_val]; split_ifs <;> omega
  simp only [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hstep]
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ 3 ≤ x.val) with h | h | h | h <;>
    simp [h, show 3 ≤ x.val → x.val ≠ 0 ∧ x.val ≠ 1 ∧ x.val ≠ 2 by omega]

/-- The element $w = s_{0,3} s_{1,4} s_{0,4} s_{0,2} s_{3,4}$ belongs to `PureCactusGroup n`
for every $n \ge 5$. -/
theorem flatGenB_mem_pure (hn : 5 ≤ n) : flatGenB hn ∈ PureCactusGroup n := by
  rw [PureCactusGroup.mem_iff]; apply Equiv.ext; intro x; apply Fin.ext
  simp only [flatGenB, map_mul, permHom_gen, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    CactusInterval.reversalPerm_apply, reflect_mkOfLt_val]
  split_ifs <;> omega

private lemma genPerm_mkOfLt (p q a b c a' b' c' : ℕ) (z z' : ℤ)
    (hpq : p < q := by omega) (hqn : q < n := by omega)
    (hab : a < b := by omega) (hbc : b < c := by omega) (hcn : c < n := by omega)
    (ha'b' : a' < b' := by omega) (hb'c' : b' < c' := by omega) (hc'n : c' < n := by omega)
    (hset : ∀ x : Fin n, (x.val = a' ∨ x.val = b' ∨ x.val = c') ↔
      (x.val = (if p ≤ a ∧ a ≤ q then p + q - a else a) ∨
       x.val = (if p ≤ b ∧ b ≤ q then p + q - b else b) ∨
       x.val = (if p ≤ c ∧ c ≤ q then p + q - c else c)) := by
      intro _; simp <;> tauto)
    (hz : (if (p ≤ a ∧ a ≤ q) ∧ (p ≤ b ∧ b ≤ q) ∧ (p ≤ c ∧ c ≤ q) then 1 - z
           else if (p ≤ a ∧ a ≤ q) ∧ (p ≤ b ∧ b ≤ q) then -z
           else if (p ≤ b ∧ b ≤ q) ∧ (p ≤ c ∧ c ≤ q) then 2 - z
           else z) = z' := by simp <;> omega) :
    tripleActionHom n (gen (CactusInterval.mkOfLt p q hpq hqn))
        (OrderedTriple.mkOfLt a b c hab hbc hcn, z) =
      (OrderedTriple.mkOfLt a' b' c' ha'b' hb'c' hc'n, z') := by
  rw [tripleActionHom_gen, OrderedTriple.genPerm_apply]
  refine Prod.ext (OrderedTriple.toFinset_injective ?_)
    (by simpa [OrderedTriple.tripleOp_def, CactusInterval.mem_iff, Fin.le_def] using hz)
  rw [OrderedTriple.toFinset_revTriple]; ext x
  simp only [Finset.mem_map, OrderedTriple.mem_toFinset_iff, Equiv.coe_toEmbedding,
    CactusInterval.reversalPerm_apply]
  let T := OrderedTriple.mkOfLt (n := n) a b c hab hbc hcn
  have heq : (∃ y, (y = T.fst ∨ y = T.snd ∨ y = T.trd) ∧
      (CactusInterval.mkOfLt p q hpq hqn).reflect y = x) ↔
      (x.val = (if p ≤ a ∧ a ≤ q then p + q - a else a) ∨
       x.val = (if p ≤ b ∧ b ≤ q then p + q - b else b) ∨
       x.val = (if p ≤ c ∧ c ≤ q then p + q - c else c)) :=
    ⟨fun ⟨_, hy, hrx⟩ ↦ by
      rcases hy with rfl | rfl | rfl <;> subst hrx
      exacts [.inl (reflect_mkOfLt_val p q hpq hqn _),
        .inr (.inl (reflect_mkOfLt_val p q hpq hqn _)),
        .inr (.inr (reflect_mkOfLt_val p q hpq hqn _))],
     fun h ↦ by
      rcases h with h | h | h
      exacts [⟨T.fst, .inl rfl, Fin.ext ((reflect_mkOfLt_val p q hpq hqn _).trans h.symm)⟩,
        ⟨T.snd, .inr (.inl rfl), Fin.ext ((reflect_mkOfLt_val p q hpq hqn _).trans h.symm)⟩,
        ⟨T.trd, .inr (.inr rfl), Fin.ext ((reflect_mkOfLt_val p q hpq hqn _).trans h.symm)⟩]⟩
  simpa [Fin.ext_iff, T] using heq.trans (hset x).symm

private lemma perm_zpow_shift {α : Type*} (σ : Equiv.Perm (α × ℤ)) (T : α) (c : ℤ)
    (h : ∀ z : ℤ, σ (T, z) = (T, z + c)) (m z : ℤ) : (σ ^ m) (T, z) = (T, z + m * c) := by
  have hnat : ∀ (τ : Equiv.Perm (α × ℤ)) (d : ℤ), (∀ y, τ (T, y) = (T, y + d)) →
      ∀ k : ℕ, ∀ y, (τ ^ k) (T, y) = (T, y + (k : ℤ) * d) := by
    intro τ d hτ k; induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ]
      exact Prod.ext rfl (by push_cast; ring)
  cases m with
  | ofNat k => simpa [zpow_natCast] using hnat σ c h k z
  | negSucc k =>
    have hinv : ∀ y : ℤ, σ⁻¹ (T, y) = (T, y + (-c)) := fun y ↦ σ.injective (by
      change (σ * σ⁻¹) (T, y) = σ (T, y + (-c))
      rw [mul_inv_cancel, Equiv.Perm.one_apply, h]; exact Prod.ext rfl (by ring))
    rw [zpow_negSucc, ← inv_pow, hnat σ⁻¹ (-c) hinv (k + 1) z, Int.negSucc_eq]
    exact Prod.ext rfl (by push_cast; ring)

private lemma cayleyWordLength_zpow_le {G : Type*} [Group G] {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (a : G) (m : ℤ) :
    Group.cayleyWordLength S (a ^ m) ≤ m.natAbs * Group.cayleyWordLength S a := by
  have hnat : ∀ k : ℕ, Group.cayleyWordLength S (a ^ k) ≤ k * Group.cayleyWordLength S a := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (hS.cayleyWordLength_mul_le (a ^ k) a).trans (Nat.add_le_add_right ih _)
  rcases Int.natAbs_eq m with hm | hm
  · conv_lhs => rw [hm, zpow_natCast]
    exact hnat m.natAbs
  · conv_lhs => rw [show m = -(m.natAbs : ℤ) by omega, zpow_neg]
    rw [hS.cayleyWordLength_inv, zpow_natCast]; exact hnat m.natAbs

private lemma not_isWordHyperbolicGroup_of_hom {G : Type*} [Group G] (hn : 5 ≤ n)
    (φ : G →* CactusGroup n) (a b : G) (hcomm : Commute a b)
    (ha : φ a = flatGenA hn ^ 3) (hb : φ b = flatGenB hn) :
    ¬ TauCeti.IsWordHyperbolicGroup G := by
  classical
  intro hhyp
  obtain ⟨_, S, hS, _⟩ := (TauCeti.isWordHyperbolicGroup_iff G).mp hhyp
  let ψ : G →* Equiv.Perm (OrderedTriple n × ℤ) := (tripleActionHom n).comp φ
  have hbound : ∀ s : G, ∃ C : ℕ, ∀ T z, |(ψ s (T, z)).2| ≤ |z| + (C : ℤ) :=
    fun s ↦ exists_tripleAction_shift_bound (φ s)
  let M : ℕ := max 1 (hS.finite.toFinset.sup fun s ↦ (hbound s).choose)
  have hball : ∀ k : ℕ, ∀ x ∈ Group.cayleyBall S k, ∀ T' z,
      |(ψ x (T', z)).2| ≤ |z| + (k : ℤ) * (M : ℤ) := by
    intro k; induction k with
    | zero =>
      intro x hx _ _; rw [Group.cayleyBall_zero, Set.mem_singleton_iff] at hx; subst hx; simp
    | succ k ih =>
      intro x hx T' z; rw [Group.cayleyBall_succ] at hx; obtain ⟨u, hu, s, hs, rfl⟩ := hx
      rw [map_mul, Equiv.Perm.mul_apply]
      have hcs : ((hbound s).choose : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast (Finset.le_sup (f := fun s ↦ (hbound s).choose)
          (hS.finite.mem_toFinset.mpr hs)).trans (le_max_right _ _)
      have := ih u hu (ψ s (T', z)).1 (ψ s (T', z)).2; have := (hbound s).choose_spec T' z
      push_cast; linarith
  have hdisp : ∀ g T, |(ψ g (T, 0)).2| ≤ (Group.cayleyWordLength S g : ℤ) * (M : ℤ) :=
    fun g T ↦ by simpa using hball _ g (hS.mem_cayleyBall_cayleyWordLength g) T 0
  let T₁ := OrderedTriple.mkOfLt (n := n) 0 1 2 (by omega) (by omega) (by omega)
  let T₂ := OrderedTriple.mkOfLt (n := n) 0 3 4 (by omega) (by omega) (by omega)
  have hA1 : ∀ z : ℤ,
      tripleActionHom n (flatGenA hn ^ 3) (T₁, z) = (T₁, z + (-6)) := fun z ↦ by
    have h1 : ∀ y : ℤ, tripleActionHom n (flatGenA hn) (T₁, y) = (T₁, y - 2) := fun y ↦ by
      simp only [flatGenA, map_mul, Equiv.Perm.mul_apply, T₁]
      rw [genPerm_mkOfLt 1 2 0 1 2 0 1 2 y (2 - y),
        genPerm_mkOfLt 0 1 0 1 2 0 1 2 (2 - y) (y - 2)]
    simp only [pow_three, map_mul, Equiv.Perm.mul_apply, h1]; exact Prod.ext rfl (by omega)
  have hB1 : ∀ z : ℤ, tripleActionHom n (flatGenB hn) (T₁, z) = (T₁, z + 0) := fun z ↦ by
    simp only [flatGenB, map_mul, Equiv.Perm.mul_apply, add_zero, T₁]
    rw [genPerm_mkOfLt 3 4 0 1 2 0 1 2 z z, genPerm_mkOfLt 0 2 0 1 2 0 1 2 z (1 - z),
      genPerm_mkOfLt 0 4 0 1 2 2 3 4 (1 - z) z, genPerm_mkOfLt 1 4 2 3 4 1 2 3 z (1 - z),
      genPerm_mkOfLt 0 3 1 2 3 0 1 2 (1 - z) z]
  have hA2 : ∀ z : ℤ,
      tripleActionHom n (flatGenA hn ^ 3) (T₂, z) = (T₂, z + 0) := fun z ↦ by
    simp only [pow_three, flatGenA, map_mul, Equiv.Perm.mul_apply, add_zero, T₂]
    rw [genPerm_mkOfLt 1 2 0 3 4 0 3 4 z z, genPerm_mkOfLt 0 1 0 3 4 1 3 4 z z,
      genPerm_mkOfLt 1 2 1 3 4 2 3 4 z z, genPerm_mkOfLt 0 1 2 3 4 2 3 4 z z,
      genPerm_mkOfLt 1 2 2 3 4 1 3 4 z z, genPerm_mkOfLt 0 1 1 3 4 0 3 4 z z]
  have hB2 : ∀ z : ℤ,
      tripleActionHom n (flatGenB hn) (T₂, z) = (T₂, z + (-3)) := fun z ↦ by
    simp only [flatGenB, map_mul, Equiv.Perm.mul_apply, ← sub_eq_add_neg, T₂]
    rw [genPerm_mkOfLt 3 4 0 3 4 0 3 4 z (2 - z), genPerm_mkOfLt 0 2 0 3 4 2 3 4 (2 - z) (2 - z),
      genPerm_mkOfLt 0 4 2 3 4 0 1 2 (2 - z) (z - 1),
      genPerm_mkOfLt 1 4 0 1 2 0 3 4 (z - 1) (3 - z),
      genPerm_mkOfLt 0 3 0 3 4 0 3 4 (3 - z) (z - 3)]
  have hact : ∀ (T : OrderedTriple n) (ca cb m k : ℤ),
      (∀ z, tripleActionHom n (flatGenA hn ^ 3) (T, z) = (T, z + ca)) →
      (∀ z, tripleActionHom n (flatGenB hn) (T, z) = (T, z + cb)) →
      (ψ (a ^ m * b ^ k) (T, 0)).2 = m * ca + k * cb := fun T ca cb m k haT hbT ↦ by
    rw [map_mul, map_zpow, map_zpow, Equiv.Perm.mul_apply,
      show ψ a = tripleActionHom n (flatGenA hn ^ 3) by simp [ψ, ha],
      show ψ b = tripleActionHom n (flatGenB hn) by simp [ψ, hb],
      perm_zpow_shift _ T cb hbT k 0, perm_zpow_shift _ T ca haT m _]
    dsimp only; ring
  let hZ := Group.isFiniteSymmGenSet_intProdSymmGenSet
  let la := Group.cayleyWordLength S a; let lb := Group.cayleyWordLength S b
  let L : ℝ := max (2 * (M : ℝ)) (max (la : ℝ) (lb : ℝ))
  have hL_ge : 1 ≤ L := le_trans (by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 1 _
    linarith) (le_max_left _ _)
  let f : Multiplicative (ℤ × ℤ) → G := fun p ↦
    a ^ (Multiplicative.toAdd p).1 * b ^ (Multiplicative.toAdd p).2
  have hZ_nh : ¬ @Metric.IsGromovHyperbolic (Multiplicative (ℤ × ℤ))
      hZ.wordMetricSpace.toPseudoMetricSpace :=
    (TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hZ).not.mp
      TauCeti.not_isWordHyperbolicGroup_multiplicative_int_prod
  refine @TauCeti.not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding G _
    (Multiplicative (ℤ × ℤ)) hZ.wordMetricSpace.toPseudoMetricSpace hZ.isRoughlyGeodesic
    hZ_nh S hS L 0 f ⟨hL_ge, le_rfl, fun x y ↦ ?_⟩ hhyp
  let m : ℤ := (Multiplicative.toAdd y).1 - (Multiplicative.toAdd x).1
  let k : ℤ := (Multiplicative.toAdd y).2 - (Multiplicative.toAdd x).2
  have hdiff : (f x)⁻¹ * f y = a ^ m * b ^ k := by
    simp only [f, m, k, mul_inv_rev, ← zpow_neg, mul_assoc]
    rw [← mul_assoc (a ^ (-(Multiplicative.toAdd x).1)), ← zpow_add,
      show -(Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 =
        (Multiplicative.toAdd y).1 - (Multiplicative.toAdd x).1 by ring,
      ← mul_assoc (b ^ (-(Multiplicative.toAdd x).2)),
      (hcomm.symm.zpow_left (-(Multiplicative.toAdd x).2)).zpow_right _,
      mul_assoc, ← zpow_add,
      show -(Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2 =
        (Multiplicative.toAdd y).2 - (Multiplicative.toAdd x).2 by ring]
  have hdist_x : @dist (Multiplicative (ℤ × ℤ)) hZ.wordMetricSpace.toDist x y =
      (m.natAbs : ℝ) + (k.natAbs : ℝ) := by
    change (Group.cayleyWordDist Group.intProdSymmGenSet x y : ℝ) = _
    rw [Group.cayleyWordDist_def, Group.cayleyWordLength_intProdSymmGenSet]
    simp [m, k, neg_add_eq_sub]
  have hdist_f : @dist G hS.wordMetricSpace.toDist (f x) (f y) =
      (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) := by
    change (Group.cayleyWordDist S (f x) (f y) : ℝ) = _; rw [Group.cayleyWordDist_def, hdiff]
  have hcoord : ∀ (t : ℤ) (c : ℕ), 1 ≤ c → ∀ (T : OrderedTriple n),
      (ψ (a ^ m * b ^ k) (T, 0)).2 = -(c : ℤ) * t →
      (t.natAbs : ℝ) ≤ (M : ℝ) * (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) := by
    intro t c hc T hv; have hd := hdisp (a ^ m * b ^ k) T
    rw [hv, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), ← Int.natCast_natAbs] at hd
    have h1 : (t.natAbs : ℤ) ≤ (c : ℤ) * (t.natAbs : ℤ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hc)
    have hr : (t.natAbs : ℝ) ≤
        (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) * (M : ℝ) := by
      exact_mod_cast h1.trans hd
    linarith
  have hm_le := hcoord m 6 (by omega) T₁ (by rw [hact T₁ (-6) 0 _ _ hA1 hB1]; ring)
  have hk_le := hcoord k 3 (by omega) T₂ (by rw [hact T₂ 0 (-3) _ _ hA2 hB2]; ring)
  have hup : (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) ≤
      (m.natAbs : ℝ) * la + (k.natAbs : ℝ) * lb := by
    exact_mod_cast (hS.cayleyWordLength_mul_le _ _).trans
      (Nat.add_le_add (cayleyWordLength_zpow_le hS a m) (cayleyWordLength_zpow_le hS b k))
  rw [hdist_x, hdist_f, sub_zero, add_zero]; constructor
  · have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge
    rw [inv_mul_eq_div, div_le_iff₀ hL_pos]
    calc (m.natAbs : ℝ) + (k.natAbs : ℝ)
        ≤ (2 * (M : ℝ)) * (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) := by linarith
      _ ≤ L * (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ = (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ) * L := mul_comm _ _
  · have hla : (la : ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hlb : (lb : ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    calc (Group.cayleyWordLength S (a ^ m * b ^ k) : ℝ)
        ≤ (m.natAbs : ℝ) * la + (k.natAbs : ℝ) * lb := hup
      _ ≤ (m.natAbs : ℝ) * L + (k.natAbs : ℝ) * L := add_le_add
          (mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _))
      _ = L * ((m.natAbs : ℝ) + (k.natAbs : ℝ)) := by ring

end FlatGenerators

/-! ### Main non-hyperbolicity theorems ($n \ge 5$) -/

/-- For every $n \ge 5$, the cactus group `CactusGroup n` is not word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ TauCeti.IsWordHyperbolicGroup (CactusGroup n) :=
  not_isWordHyperbolicGroup_of_hom hn (MonoidHom.id _) (flatGenA hn ^ 3) (flatGenB hn)
    ((commute_flatGenA_flatGenB hn).pow_left 3) rfl rfl
end CactusGroup

namespace PureCactusGroup
/-- For every $n \ge 5$, the pure cactus group `PureCactusGroup n` is not word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ TauCeti.IsWordHyperbolicGroup (PureCactusGroup n) :=
  CactusGroup.not_isWordHyperbolicGroup_of_hom hn (PureCactusGroup n).subtype
    ⟨CactusGroup.flatGenA hn ^ 3, CactusGroup.flatGenA_pow_three_mem_pure hn⟩
    ⟨CactusGroup.flatGenB hn, CactusGroup.flatGenB_mem_pure hn⟩
    (Subtype.ext ((CactusGroup.commute_flatGenA_flatGenB hn).pow_left 3)) rfl rfl
end PureCactusGroup

namespace CactusOneIndexedGroup
/-- For every $n \ge 5$, the $1$-indexed cactus group `CactusOneIndexedGroup n` is not
word-hyperbolic. -/
theorem not_isWordHyperbolicGroup_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    ¬ TauCeti.IsWordHyperbolicGroup (CactusOneIndexedGroup n) :=
  fun h ↦ CactusGroup.not_isWordHyperbolicGroup_of_five_le hn
    ((cactusOneIndexedMulEquiv n).isWordHyperbolicGroup_iff.mp h)
end CactusOneIndexedGroup

/-! ### Low-degree positive witnesses ($n \le 3$) -/

namespace CactusGroup
/-- For every $n \le 2$, `CactusGroup n` is finite and hence word-hyperbolic. -/
theorem isWordHyperbolicGroup_of_le_two {n : ℕ} (hn : n ≤ 2) :
    TauCeti.IsWordHyperbolicGroup (CactusGroup n) := by
  rcases (by omega : n ≤ 1 ∨ n = 2) with h1 | rfl
  · have _ : Subsingleton (CactusGroup n) := subsingleton_of_le_one h1
    have _ : Finite (CactusGroup n) := Finite.of_subsingleton
    exact TauCeti.isWordHyperbolicGroup_of_finite (CactusGroup n)
  · have _ : Finite (CactusGroup 2) :=
      Finite.of_equiv (Multiplicative (ZMod 2)) twoMulEquiv.symm.toEquiv
    exact TauCeti.isWordHyperbolicGroup_of_finite (CactusGroup 2)

section DegreeThree

/-- Affine $\mathbb{Z}$-coordinate position map on `CactusGroup 3` obtained from the unique triple
$(0, 1, 2)$. -/
@[expose] def posThree (g : CactusGroup 3) : ℤ :=
  let t : OrderedTriple 3 := OrderedTriple.mkOfLt 0 1 2 (by decide) (by decide) (by decide)
  if (tripleActionHom 3 g (t, 0)).2 < (tripleActionHom 3 g (t, 1)).2 then
    2 * (tripleActionHom 3 g (t, 0)).2 else 2 * (tripleActionHom 3 g (t, 0)).2 - 1

lemma posThree_def (g : CactusGroup 3) : posThree g =
    let t : OrderedTriple 3 := OrderedTriple.mkOfLt 0 1 2 (by decide) (by decide) (by decide)
    if (tripleActionHom 3 g (t, 0)).2 < (tripleActionHom 3 g (t, 1)).2 then
      2 * (tripleActionHom 3 g (t, 0)).2 else 2 * (tripleActionHom 3 g (t, 0)).2 - 1 := rfl

private abbrev s01_3 : CactusGroup 3 := gen (CactusInterval.mkOfLt 0 1 (by decide) (by decide))

private abbrev s02_3 : CactusGroup 3 := gen (CactusInterval.mkOfLt 0 2 (by decide) (by decide))

private abbrev t012_3 : OrderedTriple 3 :=
  OrderedTriple.mkOfLt 0 1 2 (by decide) (by decide) (by decide)

private abbrev genSet3 : Set (CactusGroup 3) := {1, s01_3, s02_3}

private lemma orderedTriple3_unique (T : OrderedTriple 3) : T = t012_3 := by
  have : T.fst.val < T.snd.val := T.fst_lt_snd
  have : T.snd.val < T.trd.val := T.snd_lt_trd; have : T.trd.val < 3 := T.trd.isLt
  apply OrderedTriple.ext <;> apply Fin.ext <;>
    simp only [OrderedTriple.mkOfLt_fst_val, OrderedTriple.mkOfLt_snd_val,
      OrderedTriple.mkOfLt_trd_val] <;> omega

private lemma isFiniteSymmGenSet_genSet3 : Group.IsFiniteSymmGenSet genSet3 := by
  refine ⟨((Set.finite_singleton _).insert _).insert _, Set.mem_insert 1 _, ?_, ?_⟩
  · ext x; simp only [Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro (h | h | h)
      exacts [.inl (inv_eq_one.mp h), .inr (.inl (by rw [← inv_inv x, h]; exact gen_inv _)),
        .inr (.inr (by rw [← inv_inv x, h]; exact gen_inv _))]
    · rintro (rfl | rfl | rfl)
      exacts [.inl inv_one, .inr (.inl (gen_inv _)), .inr (.inr (gen_inv _))]
  · rw [eq_top_iff, ← closure_range_gen 3, Subgroup.closure_le]; rintro _ ⟨I, rfl⟩
    have ha : s01_3 ∈ Subgroup.closure genSet3 := Subgroup.subset_closure (.inr (.inl rfl))
    have hc : s02_3 ∈ Subgroup.closure genSet3 := Subgroup.subset_closure (.inr (.inr rfl))
    have : I.left.val < I.right.val := I.lt; have : I.right.val < 3 := I.right.isLt
    have hsub : CactusInterval.mkOfLt (n := 3) 0 1 (by decide) (by decide) ≤
        CactusInterval.mkOfLt (n := 3) 0 2 (by decide) (by decide) := by decide
    have heq : (CactusInterval.mkOfLt (n := 3) 0 2 (by decide) (by decide)).conjInterval
        (CactusInterval.mkOfLt (n := 3) 0 1 (by decide) (by decide)) hsub =
        CactusInterval.mkOfLt (n := 3) 1 2 (by decide) (by decide) := by
      apply CactusInterval.ext <;> apply Fin.ext <;> simp
    have hs12 := (heq ▸ gen_conj_gen hsub).symm
    rcases (by omega : (I.left.val = 0 ∧ I.right.val = 1) ∨
        (I.left.val = 1 ∧ I.right.val = 2) ∨ (I.left.val = 0 ∧ I.right.val = 2)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [show I = CactusInterval.mkOfLt 0 1 (by decide) (by decide) from
        CactusInterval.ext (Fin.ext h1) (Fin.ext h2)]
    · rw [show I = CactusInterval.mkOfLt 1 2 (by decide) (by decide) from
        CactusInterval.ext (Fin.ext h1) (Fin.ext h2), hs12]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hc ha) hc
    · rwa [show I = CactusInterval.mkOfLt 0 2 (by decide) (by decide) from
        CactusInterval.ext (Fin.ext h1) (Fin.ext h2)]

private def enc3 (m : ℤ) : CactusGroup 3 :=
  if m % 2 = 0 then (s02_3 * s01_3) ^ (m / 2) else (s02_3 * s01_3) ^ (m / 2) * s02_3

private lemma enc3_six_mul (k : ℤ) : enc3 (6 * k) = (s02_3 * s01_3) ^ (3 * k) := by
  simp [enc3, show (6 * k) % 2 = 0 by omega, show (6 * k) / 2 = 3 * k by omega]

private lemma tripleAction_s02_3 (y : ℤ) :
    tripleActionHom 3 s02_3 (t012_3, y) = (t012_3, 1 - y) :=
  Prod.ext (orderedTriple3_unique _) (by
    simp only [tripleActionHom_gen, OrderedTriple.genPerm_apply, OrderedTriple.tripleOp_def]
    rw [ite_eq_left (by decide)])

private lemma tripleAction_ca3 (k z : ℤ) :
    tripleActionHom 3 ((s02_3 * s01_3) ^ k) (t012_3, z) = (t012_3, z + k) := by
  have hs01 : ∀ y, tripleActionHom 3 s01_3 (t012_3, y) = (t012_3, -y) := fun y ↦
    Prod.ext (orderedTriple3_unique _) (by
      simp only [tripleActionHom_gen, OrderedTriple.genPerm_apply, OrderedTriple.tripleOp_def]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)])
  rw [map_zpow]
  refine (perm_zpow_shift (tripleActionHom 3 (s02_3 * s01_3)) t012_3 1 (fun y ↦ ?_) k z).trans
    (Prod.ext rfl (by ring))
  rw [map_mul, Equiv.Perm.mul_apply, hs01, tripleAction_s02_3]; exact Prod.ext rfl (by ring)

private lemma enc3_mul_s02 (m : ℤ) :
    enc3 m * s02_3 = if m % 2 = 0 then enc3 (m + 1) else enc3 (m - 1) := by
  by_cases hm : m % 2 = 0
  · simp only [enc3, hm, ↓reduceIte, show (m + 1) % 2 ≠ 0 by omega,
      show (m + 1) / 2 = m / 2 by omega]
  · simp only [enc3, hm, ↓reduceIte, show (m - 1) % 2 = 0 by omega,
      show (m - 1) / 2 = m / 2 by omega, mul_assoc, gen_mul_gen_self, mul_one]

private lemma enc3_mul_s01 (m : ℤ) :
    enc3 m * s01_3 = if m % 2 = 0 then enc3 (m - 1) else enc3 (m + 1) := by
  by_cases hm : m % 2 = 0
  · simp only [enc3, hm, ↓reduceIte, show (m - 1) % 2 ≠ 0 by omega,
      show (m - 1) / 2 = m / 2 - 1 by omega]
    conv_lhs => rw [show m / 2 = m / 2 - 1 + 1 by omega, zpow_add_one]
    rw [mul_assoc, mul_assoc, gen_mul_gen_self, mul_one]
  · simp only [enc3, hm, ↓reduceIte, show (m + 1) % 2 = 0 by omega,
      show (m + 1) / 2 = m / 2 + 1 by omega, mul_assoc, zpow_add_one]

private lemma posThree_enc3 (m : ℤ) : posThree (enc3 m) = m := by
  by_cases hm : m % 2 = 0
  · simp only [posThree, enc3, hm, ↓reduceIte, tripleAction_ca3]
    rw [ite_eq_left (by omega)]; omega
  · simp only [posThree, enc3, hm, ↓reduceIte, map_mul, Equiv.Perm.mul_apply,
      tripleAction_s02_3, tripleAction_ca3]; rw [ite_eq_right (by omega)]; omega

private lemma enc3_posThree (g : CactusGroup 3) : enc3 (posThree g) = g := by
  suffices h : ∃ m : ℤ, enc3 m = g by obtain ⟨m, rfl⟩ := h; rw [posThree_enc3]
  have hsub : g ∈ Submonoid.closure genSet3 := by
    rw [isFiniteSymmGenSet_genSet3.submonoid_closure_eq_top]; trivial
  have hstep : ∀ x ∈ Submonoid.closure genSet3, ∀ m, ∃ m', enc3 m' = enc3 m * x := by
    intro x hx; induction hx using Submonoid.closure_induction with
    | mem s hs =>
      intro m; rcases hs with rfl | rfl | rfl
      · exact ⟨m, (mul_one _).symm⟩
      · have h := enc3_mul_s01 m
        by_cases hm : m % 2 = 0 <;> simp [hm] at h <;> exact ⟨_, h.symm⟩
      · have h := enc3_mul_s02 m
        by_cases hm : m % 2 = 0 <;> simp [hm] at h <;> exact ⟨_, h.symm⟩
    | one => intro m; exact ⟨m, (mul_one _).symm⟩
    | mul u v _ _ ihu ihv =>
      intro m; obtain ⟨m₁, hm₁⟩ := ihu m; obtain ⟨m₂, hm₂⟩ := ihv m₁
      exact ⟨m₂, by rw [hm₂, hm₁, mul_assoc]⟩
  simpa [enc3] using hstep g hsub 0

/-- `CactusGroup 3` is word-hyperbolic: its Cayley graph on $\{1, s_{0,1}, s_{0,2}\}$ is
isometrically equivalent to $\mathbb{Z}$. -/
theorem isWordHyperbolicGroup_three : TauCeti.IsWordHyperbolicGroup (CactusGroup 3) := by
  have hS := isFiniteSymmGenSet_genSet3
  refine (TauCeti.isWordHyperbolicGroup_iff _).mpr ⟨hS.fg, genSet3, hS, ?_⟩
  have hlo : ∀ k : ℕ, ∀ x y : CactusGroup 3,
      x⁻¹ * y ∈ Group.cayleyBall genSet3 k → (posThree y - posThree x).natAbs ≤ k := by
    intro k; induction k with
    | zero =>
      intro x y h; rw [Group.cayleyBall_zero, Set.mem_singleton_iff, inv_mul_eq_one] at h
      subst h; simp
    | succ k ih =>
      intro x y h; rw [Group.cayleyBall_succ] at h; obtain ⟨u, hu, s, hs, heq⟩ := h
      have hy : y = (x * u) * s := by dsimp only at heq; rw [mul_assoc, heq, mul_inv_cancel_left]
      have h1 := ih x (x * u) (by simpa using hu)
      have h2 : |posThree y - posThree (x * u)| ≤ 1 := by
        rw [hy]; set m := posThree (x * u); rcases hs with rfl | rfl | rfl
        · simp [m]
        · rw [← enc3_posThree (x * u), enc3_mul_s01 m]
          by_cases hm : m % 2 = 0 <;> simp [hm, posThree_enc3]
        · rw [← enc3_posThree (x * u), enc3_mul_s02 m]
          by_cases hm : m % 2 = 0 <;> simp [hm, posThree_enc3]
      have := abs_le.mp h2; omega
  have hhi : ∀ k : ℕ, ∀ m₁ m₂ : ℤ, (m₂ - m₁).natAbs ≤ k →
      (enc3 m₁)⁻¹ * enc3 m₂ ∈ Group.cayleyBall genSet3 k := by
    intro k; induction k with
    | zero =>
      intro m₁ m₂ h; rw [show m₂ = m₁ by omega, inv_mul_cancel, Group.cayleyBall_zero]; rfl
    | succ k ih =>
      intro m₁ m₂ h
      by_cases hle : (m₂ - m₁).natAbs ≤ k
      · exact Group.cayleyBall_mono hS.one_mem (Nat.le_succ k) (ih m₁ m₂ hle)
      · rw [Group.cayleyBall_succ]
        have hsm : ∀ m, (enc3 m)⁻¹ * enc3 (m + 1) ∈ genSet3 ∧
            (enc3 m)⁻¹ * enc3 (m - 1) ∈ genSet3 := fun m ↦ by
          by_cases hm : m % 2 = 0
          · have h1 := enc3_mul_s02 m; have h2 := enc3_mul_s01 m
            simp only [hm, ↓reduceIte] at h1 h2
            exact ⟨by rw [← h1, inv_mul_cancel_left]; exact .inr (.inr rfl),
              by rw [← h2, inv_mul_cancel_left]; exact .inr (.inl rfl)⟩
          · have h1 := enc3_mul_s01 m; have h2 := enc3_mul_s02 m
            simp only [hm, ↓reduceIte] at h1 h2
            exact ⟨by rw [← h1, inv_mul_cancel_left]; exact .inr (.inl rfl),
              by rw [← h2, inv_mul_cancel_left]; exact .inr (.inr rfl)⟩
        have hmul : ∀ u v w : CactusGroup 3,
            (u⁻¹ * v) * (v⁻¹ * w) = u⁻¹ * w := fun u v w ↦ by
          rw [mul_assoc, ← mul_assoc v, mul_inv_cancel, one_mul]
        rcases le_or_gt m₁ m₂ with _ | _
        · exact ⟨(enc3 m₁)⁻¹ * enc3 (m₂ - 1), ih m₁ (m₂ - 1) (by omega),
            (enc3 (m₂ - 1))⁻¹ * enc3 m₂, by simpa using (hsm (m₂ - 1)).1, hmul _ _ _⟩
        · exact ⟨(enc3 m₁)⁻¹ * enc3 (m₂ + 1), ih m₁ (m₂ + 1) (by omega),
            (enc3 (m₂ + 1))⁻¹ * enc3 m₂, by simpa using (hsm (m₂ + 1)).2, hmul _ _ _⟩
  have hisom :
      @Isometry (CactusGroup 3) ℤ hS.wordMetricSpace.toPseudoEMetricSpace _ posThree := by
    rw [@isometry_iff_dist_eq (CactusGroup 3) ℤ hS.wordMetricSpace.toPseudoMetricSpace _]
    intro x y; change |((posThree x : ℤ) : ℝ) - ((posThree y : ℤ) : ℝ)| =
      (Group.cayleyWordDist genSet3 x y : ℝ)
    have hnat : (posThree y - posThree x).natAbs = Group.cayleyWordDist genSet3 x y := by
      rw [Group.cayleyWordDist_def]
      refine le_antisymm (hlo _ x y (hS.mem_cayleyBall_cayleyWordLength _)) ?_
      have hm := hhi (posThree y - posThree x).natAbs (posThree x) (posThree y) le_rfl
      rw [enc3_posThree, enc3_posThree] at hm; exact Group.cayleyWordLength_le_of_mem hm
    rw [← hnat, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
      abs_sub_comm]
  exact @Isometry.isGromovHyperbolic (CactusGroup 3) ℤ hS.wordMetricSpace.toPseudoMetricSpace
    _ _ _ hisom

private lemma permHom_ca3_pow_three : permHom (s02_3 * s01_3) ^ 3 = 1 := by
  apply Equiv.ext; intro x; fin_cases x <;> decide

private lemma permHom_enc3_eq_one_iff (m : ℤ) :
    permHom (enc3 m) = 1 ↔ ∃ k : ℤ, m = 6 * k := by
  have hzpow_mod : ∀ t : ℤ, permHom (s02_3 * s01_3) ^ t =
      permHom (s02_3 * s01_3) ^ (t % 3).toNat := fun t ↦ by
    have hrem : ((t % 3).toNat : ℤ) = t % 3 :=
      Int.toNat_of_nonneg (Int.emod_nonneg t (by decide))
    calc permHom (s02_3 * s01_3) ^ t
        = permHom (s02_3 * s01_3) ^ (3 * (t / 3) + t % 3) := by rw [Int.mul_ediv_add_emod]
      _ = (permHom (s02_3 * s01_3) ^ (3 : ℕ)) ^ (t / 3) *
            permHom (s02_3 * s01_3) ^ (t % 3) := by
          rw [zpow_add, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
      _ = permHom (s02_3 * s01_3) ^ ((t % 3).toNat : ℤ) := by
          rw [permHom_ca3_pow_three, one_zpow, one_mul, hrem]
      _ = permHom (s02_3 * s01_3) ^ (t % 3).toNat := zpow_natCast _ _
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · by_cases hm : m % 2 = 0
    · simp only [enc3, hm, ↓reduceIte, map_zpow] at h1; rw [hzpow_mod] at h1
      rcases (by omega : ((m / 2) % 3).toNat = 0 ∨ ((m / 2) % 3).toNat = 1 ∨
          ((m / 2) % 3).toNat = 2) with hr | hr | hr
      · exact ⟨(m / 2) / 3, by omega⟩
      · rw [hr] at h1; exact absurd (congrArg (fun σ ↦ σ 0) h1) (by decide)
      · rw [hr] at h1; exact absurd (congrArg (fun σ ↦ σ 0) h1) (by decide)
    · simp only [enc3, hm, ↓reduceIte] at h1; rw [map_mul, map_zpow, hzpow_mod] at h1
      rcases (by omega : ((m / 2) % 3).toNat = 0 ∨ ((m / 2) % 3).toNat = 1 ∨
          ((m / 2) % 3).toNat = 2) with hr | hr | hr
      · rw [hr] at h1; exact absurd (congrArg (fun σ ↦ σ 0) h1) (by decide)
      · rw [hr] at h1; exact absurd (congrArg (fun σ ↦ σ 1) h1) (by decide)
      · rw [hr] at h1; exact absurd (congrArg (fun σ ↦ σ 0) h1) (by decide)
  · rintro ⟨k, rfl⟩
    rw [enc3_six_mul, map_zpow, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      zpow_natCast, permHom_ca3_pow_three, one_zpow]

end DegreeThree
end CactusGroup

namespace PureCactusGroup

/-- For every $n \le 2$, `PureCactusGroup n` is trivial (hence finite and word-hyperbolic). -/
theorem isWordHyperbolicGroup_of_le_two {n : ℕ} (hn : n ≤ 2) :
    TauCeti.IsWordHyperbolicGroup (PureCactusGroup n) := by
  rcases (by omega : n ≤ 1 ∨ n = 2) with h1 | rfl
  · have _ : Subsingleton (CactusGroup n) := CactusGroup.subsingleton_of_le_one h1
    have _ : Finite (PureCactusGroup n) := Finite.of_subsingleton
    exact TauCeti.isWordHyperbolicGroup_of_finite (PureCactusGroup n)
  · have _ : Subsingleton (PureCactusGroup 2) := ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (by
      rw [CactusGroup.pureCactusGroup_two_eq_bot] at hx hy
      dsimp only; rw [Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy])⟩
    have _ : Finite (PureCactusGroup 2) := Finite.of_subsingleton
    exact TauCeti.isWordHyperbolicGroup_of_finite (PureCactusGroup 2)

/-- Canonical isomorphism `PureCactusGroup 3 ≃* Multiplicative ℤ` generated by
$(s_{0,2} s_{0,1})^3$. -/
@[expose] def threeMulEquiv : PureCactusGroup 3 ≃* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (CactusGroup.posThree g.val / 6)
  invFun k := ⟨(CactusGroup.gen (CactusInterval.mkOfLt 0 2 (by decide) (by decide)) *
      CactusGroup.gen (CactusInterval.mkOfLt 0 1 (by decide) (by decide))) ^
        (3 * Multiplicative.toAdd k), by
    rw [PureCactusGroup.mem_iff, map_zpow, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      zpow_natCast, CactusGroup.permHom_ca3_pow_three, one_zpow]⟩
  left_inv g := Subtype.ext <| by
    obtain ⟨k, hk⟩ := (CactusGroup.permHom_enc3_eq_one_iff _).mp
      (by rw [CactusGroup.enc3_posThree]; exact g.2)
    change (CactusGroup.s02_3 * CactusGroup.s01_3) ^
      (3 * (CactusGroup.posThree g.val / 6)) = g.val
    rw [show CactusGroup.posThree g.val / 6 = k by omega, ← CactusGroup.enc3_six_mul, ← hk,
      CactusGroup.enc3_posThree]
  right_inv k := by
    change Multiplicative.ofAdd (CactusGroup.posThree
      ((CactusGroup.s02_3 * CactusGroup.s01_3) ^ (3 * Multiplicative.toAdd k)) / 6) = k
    rw [← CactusGroup.enc3_six_mul, CactusGroup.posThree_enc3,
      show 6 * Multiplicative.toAdd k / 6 = Multiplicative.toAdd k by omega]; simp
  map_mul' g₁ g₂ := by
    obtain ⟨k₁, hk₁⟩ := (CactusGroup.permHom_enc3_eq_one_iff _).mp
      (by rw [CactusGroup.enc3_posThree]; exact g₁.2)
    obtain ⟨k₂, hk₂⟩ := (CactusGroup.permHom_enc3_eq_one_iff _).mp
      (by rw [CactusGroup.enc3_posThree]; exact g₂.2)
    have hmul : (g₁ * g₂).val = CactusGroup.enc3 (6 * (k₁ + k₂)) := by
      change g₁.val * g₂.val = _; rw [← CactusGroup.enc3_posThree g₁.val,
        ← CactusGroup.enc3_posThree g₂.val, hk₁, hk₂, CactusGroup.enc3_six_mul,
        CactusGroup.enc3_six_mul, CactusGroup.enc3_six_mul, ← zpow_add]; congr 1; omega
    change Multiplicative.ofAdd (CactusGroup.posThree (g₁ * g₂).val / 6) =
      Multiplicative.ofAdd (CactusGroup.posThree g₁.val / 6) *
        Multiplicative.ofAdd (CactusGroup.posThree g₂.val / 6)
    rw [hmul, CactusGroup.posThree_enc3, hk₁, hk₂, ← ofAdd_add]; congr 1; omega

@[simp, grind =] lemma threeMulEquiv_apply (g : PureCactusGroup 3) :
    threeMulEquiv g = Multiplicative.ofAdd (CactusGroup.posThree g.val / 6) := rfl

@[simp, grind =] lemma threeMulEquiv_symm_val (k : Multiplicative ℤ) :
    (threeMulEquiv.symm k).val =
      (CactusGroup.gen (CactusInterval.mkOfLt 0 2 (by decide) (by decide)) *
       CactusGroup.gen (CactusInterval.mkOfLt 0 1 (by decide) (by decide))) ^
        (3 * Multiplicative.toAdd k) := rfl

/-- The pure cactus group `PureCactusGroup 3` is isomorphic to $\mathbb{Z}$ and hence
word-hyperbolic. -/
theorem isWordHyperbolicGroup_three : TauCeti.IsWordHyperbolicGroup (PureCactusGroup 3) :=
  threeMulEquiv.isWordHyperbolicGroup_iff.mpr TauCeti.isWordHyperbolicGroup_multiplicative_int
end PureCactusGroup

namespace CactusOneIndexedGroup
/-- For every $n \le 2$, `CactusOneIndexedGroup n` is word-hyperbolic. -/
theorem isWordHyperbolicGroup_of_le_two {n : ℕ} (hn : n ≤ 2) :
    TauCeti.IsWordHyperbolicGroup (CactusOneIndexedGroup n) :=
  (cactusOneIndexedMulEquiv n).isWordHyperbolicGroup_iff.mpr
    (CactusGroup.isWordHyperbolicGroup_of_le_two hn)

/-- The $1$-indexed cactus group `CactusOneIndexedGroup 3` is word-hyperbolic. -/
theorem isWordHyperbolicGroup_three : TauCeti.IsWordHyperbolicGroup (CactusOneIndexedGroup 3) :=
  (cactusOneIndexedMulEquiv 3).isWordHyperbolicGroup_iff.mpr CactusGroup.isWordHyperbolicGroup_three
end CactusOneIndexedGroup

end PaperLib

