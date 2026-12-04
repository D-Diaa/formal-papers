module

public import PaperLib.KnotTheory.Homfly.HeckeFiltration
public import PaperLib.KnotTheory.JonesPolynomial.ConnectedSum

import PaperLib.GroupTheory.Braid.GarsideNormalForm
import PaperLib.KnotTheory.Braid.HalfTwist

/-!
# Single-Crossing Connected-Sum Destabilization and Rudolph's Square-Ending Theorem

This module proves three structural theorems for closed braids and positive braid knots:

1. **Single-crossing connected-sum Markov equivalence**: connecting two disjoint-block braids
   `b₁ ∈ BraidGroup (n + 1)` and `b₂ ∈ BraidGroup (m + 1)` by a single crossing `σ_n^ε` (`ε : ℤˣ`)
   at the separating level `n` is Markov equivalent to their connected sum `⟨n, b₁⟩.connectedSum
   ⟨m, b₂⟩`. Consequently, any braid word using some generator level `i` exactly once destabilizes
   to a connected sum on one fewer strand while preserving positivity and subtracting `1` from the
   word length; every braid knot of length `m` on `m + 1` strands is Markov equivalent to the
   trivial `1`-strand braid; and every braid knot reduces to a reduced braid word (every generator
   level appearing at least twice).
2. **Cyclic-shift length-drop theorem for full cycles**: for any single `(m + 1)`-cycle
   `π : Equiv.Perm (Fin (m + 1))` whose Coxeter length exceeds `m`, Matsumoto's positive lift
   `BraidGroup.ofPerm π` is conjugate in `BraidGroup (m + 1)` to
   `(α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid` for a positive braid word `α` of length
   `(permCoxeterSystem (m + 1)).length π - 2`.
3. **Rudolph's square-ending theorem**: every positive braid word `w : BraidWord (m + 1)` closing
   to a knot with `m < w.length` is conjugate (hence Markov equivalent) in `BraidGroup (m + 1)` to
   a positive braid word of the same length ending in a repeated generator `[(i, 1), (i, 1)]`.

## Main declarations

- `TauCeti.MarkovBraid.markovEquiv_disjointUnion_mul_sigma_zpow_connectedSum`,
  `TauCeti.MarkovBraid.markovEquiv_disjointUnion_mul_sigma_connectedSum`,
  `TauCeti.MarkovBraid.markovEquiv_disjointUnion_mul_sigma_inv_connectedSum`: single-crossing
  connected-sum Markov equivalences across arbitrary block sizes.
- `TauCeti.BraidWord.IsReduced`, `TauCeti.BraidWord.isReduced_def`,
  `TauCeti.BraidWord.isReduced_iff`, `TauCeti.BraidWord.IsReduced.two_mul_le_length`,
  `TauCeti.BraidWord.isReduced_nil_of_le_one`, `TauCeti.BraidWord.isReduced_trefoil_two`,
  `TauCeti.BraidWord.not_isReduced_single_sigma_zero`: reduced braid-word predicate (each level
  used at least twice), length bound, and nontrivial witnesses on `BraidWord 2`.
- `TauCeti.BraidWord.one_le_countP_of_isKnot`,
  `TauCeti.BraidWord.exists_markovEquiv_connectedSum_of_countP_eq_one`,
  `TauCeti.BraidWord.exists_markovEquiv_of_countP_eq_one`,
  `TauCeti.BraidWord.markovEquiv_one_of_length_eq`,
  `TauCeti.BraidWord.exists_markovEquiv_isReduced`,
  `TauCeti.BraidWord.IsPositive.exists_markovEquiv_isReduced`: single-use level destabilization,
  minimal-length unknot recognition, and reduction of closed braid knots to reduced words.
- `TauCeti.BraidGroup.exists_conj_ofPerm_eq_append_sq`: cyclic-shift length-drop theorem for
  Matsumoto lifts of non-Coxeter full cycles in `Equiv.Perm (Fin (m + 1))`.
- `TauCeti.BraidWord.IsPositive.exists_conj_append_sq`,
  `TauCeti.BraidWord.IsPositive.exists_markovEquiv_append_sq`: Rudolph's square-ending theorem for
  positive braid knots of length exceeding the braid index minus one.
-/

public section

namespace TauCeti

/-! ### 1. Single-Crossing Connected-Sum Markov Equivalence -/

section ConnectedSumMarkov

open BraidGroup

private lemma congr_hom_ext_aux {a b c : ℕ} (h : b = c)
    {f : BraidGroup (a + 1) →* BraidGroup b} {g : BraidGroup (a + 1) →* BraidGroup c}
    (hfg : ∀ i : Fin a, PaperLib.BraidGroup.congr h (f (sigma i)) = g (sigma i))
    (x : BraidGroup (a + 1)) :
    PaperLib.BraidGroup.congr h (f x) = g x :=
  DFunLike.congr_fun
    (BraidGroup.hom_ext fun i ↦ by simpa using hfg i :
      (PaperLib.BraidGroup.congr h).toMonoidHom.comp f = g) x

private lemma congr_natAdd_natAdd_one {n m : ℕ} (b : BraidGroup (m + 1)) :
    PaperLib.BraidGroup.congr (by omega : (n + 1) + m + 1 = n + (m + 1) + 1)
        (natAdd (n + 1) b) =
      natAdd n (PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2) (natAdd 1 b)) :=
  congr_hom_ext_aux _
    (f := natAdd (n + 1))
    (g := (natAdd n).comp
      ((PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2)).toMonoidHom.comp (natAdd 1)))
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, natAdd_sigma,
        PaperLib.BraidGroup.congr_sigma]
      congr 1; ext; simp only [Fin.val_cast, Fin.val_natAdd]; omega) b

private lemma congr_castAdd_strandIncl_eq {n m : ℕ} (b : BraidGroup (n + 1)) :
    PaperLib.BraidGroup.congr (by omega : (n + 1) + m + 1 = n + (m + 1) + 1)
        (castAdd m (strandIncl b)) =
      strandIncl (castAdd m b) := by
  rw [← PaperLib.BraidGroup.castAdd_succ]
  exact congr_hom_ext_aux _ (f := (castAdd m).comp strandIncl) (g := castAdd (m + 1))
    (fun i ↦ by
      simp only [MonoidHom.comp_apply, strandIncl_sigma, castAdd_sigma,
        PaperLib.BraidGroup.congr_sigma]
      congr 1) b

private lemma congr_sigma_mid {n m : ℕ} :
    PaperLib.BraidGroup.congr (by omega : (n + 1) + m + 1 = n + (m + 1) + 1)
        (sigma (⟨n, by omega⟩ : Fin ((n + 1) + m))) =
      natAdd n (sigma (0 : Fin (m + 1))) := by
  rw [PaperLib.BraidGroup.congr_sigma, natAdd_sigma]; congr 1

private lemma fullDescSweep_conj_sigma_zero (m : ℕ) :
    PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2)
        (natAdd 1 (PaperLib.BraidGroup.fullDescSweep m)) *
        sigma (0 : Fin (m + 1)) *
        (PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2)
          (natAdd 1 (PaperLib.BraidGroup.fullDescSweep m)))⁻¹ =
      (strandIncl (PaperLib.BraidGroup.fullDescSweep m))⁻¹ * sigma (Fin.last m) *
        strandIncl (PaperLib.BraidGroup.fullDescSweep m) := by
  set v₀ : BraidGroup (m + 2) :=
    PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2)
      (natAdd 1 (PaperLib.BraidGroup.fullDescSweep m))
  set w₀ : BraidGroup (m + 2) := strandIncl (PaperLib.BraidGroup.fullDescSweep m)
  have hkey : w₀ * (v₀ * sigma (0 : Fin (m + 1))) = sigma (Fin.last m) * w₀ * v₀ := by
    rw [PaperLib.BraidGroup.natAdd_one_fullDescSweep_mul_sigma_zero m,
      ← PaperLib.BraidGroup.fullDescSweep_mul_natAdd_one (PaperLib.BraidGroup.fullDescSweep m),
      PaperLib.BraidGroup.fullDescSweep_succ m]
  calc
    v₀ * sigma (0 : Fin (m + 1)) * v₀⁻¹
      = w₀⁻¹ * (w₀ * (v₀ * sigma (0 : Fin (m + 1)))) * v₀⁻¹ := by group
    _ = w₀⁻¹ * (sigma (Fin.last m) * w₀ * v₀) * v₀⁻¹ := by rw [hkey]
    _ = w₀⁻¹ * sigma (Fin.last m) * w₀ := by group

/-- Connecting two disjoint-block braids `b₁ : BraidGroup (n + 1)` and `b₂ : BraidGroup (m + 1)`
by a single positive crossing `σ_n` at the separating level is Markov equivalent to their
connected sum `⟨n, b₁⟩.connectedSum ⟨m, b₂⟩`. -/
theorem MarkovBraid.markovEquiv_disjointUnion_mul_sigma_connectedSum {n m : ℕ}
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    MarkovEquiv
      ⟨(n + 1) + m,
        castAdd m (strandIncl b₁) * natAdd (n + 1) b₂ * sigma ⟨n, by omega⟩⟩
      ((⟨n, b₁⟩ : MarkovBraid).connectedSum ⟨m, b₂⟩) := by
  rw [PaperLib.MarkovBraid.congr (by omega : (n + 1) + m = n + (m + 1)),
    map_mul, map_mul, congr_castAdd_strandIncl_eq, congr_natAdd_natAdd_one, congr_sigma_mid]
  let b₁' : BraidGroup (n + (m + 1) + 1) := strandIncl (castAdd m b₁)
  let b₂' : BraidGroup (n + (m + 1) + 1) :=
    natAdd n (PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2) (natAdd 1 b₂))
  let s₀ : BraidGroup (n + (m + 1) + 1) := natAdd n (sigma (0 : Fin (m + 1)))
  let v : BraidGroup (n + (m + 1) + 1) :=
    natAdd n (PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2)
      (natAdd 1 (PaperLib.BraidGroup.fullDescSweep m)))
  let w₀ : BraidGroup (n + m + 1) := natAdd n (PaperLib.BraidGroup.fullDescSweep m)
  have hcomm : ∀ g : BraidGroup (m + 1),
      Commute b₁'
        (natAdd n (PaperLib.BraidGroup.congr (by omega : 1 + m + 1 = m + 2) (natAdd 1 g))) :=
    fun g ↦ by
      have h := congrArg (PaperLib.BraidGroup.congr (by omega : (n + 1) + m + 1 = n + (m + 1) + 1))
        (commute_castAdd_strandIncl_natAdd_succ b₁ g).eq
      rw [map_mul, map_mul, congr_castAdd_strandIncl_eq, congr_natAdd_natAdd_one] at h
      exact h
  have hstep1 : MarkovEquiv ⟨n + (m + 1), b₁' * b₂' * s₀⟩ ⟨n + (m + 1), b₁' * s₀ * b₂'⟩ := by
    have hc := (IsMarkovMove.conj (b₁' * s₀ * b₂') b₂').markovEquiv
    have heq : b₂' * (b₁' * s₀ * b₂') * b₂'⁻¹ = b₁' * b₂' * s₀ := by
      calc b₂' * (b₁' * s₀ * b₂') * b₂'⁻¹ = (b₂' * b₁') * s₀ := by group
        _ = (b₁' * b₂') * s₀ := by rw [(hcomm b₂).symm.eq]
    rwa [heq] at hc
  have hshift_b₂ : v * s₀ * b₂' = strandIncl (natAdd n b₂) * (v * s₀) := by
    dsimp only [v, s₀, b₂']
    rw [← map_mul, ← map_mul, PaperLib.BraidGroup.natAdd_one_fullDescSweep_mul_sigma_zero m,
      PaperLib.BraidGroup.fullDescSweep_mul_natAdd_one b₂, map_mul,
      PaperLib.BraidGroup.natAdd_strandIncl,
      ← PaperLib.BraidGroup.natAdd_one_fullDescSweep_mul_sigma_zero m, map_mul]
  have hconj_s₀ : v * s₀ * v⁻¹ =
      (strandIncl w₀)⁻¹ * sigma (Fin.last (n + m)) * strandIncl w₀ := by
    have h := congrArg (natAdd n) (fullDescSweep_conj_sigma_zero m)
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
      PaperLib.BraidGroup.natAdd_strandIncl, natAdd_sigma n (Fin.last m)] at h
    have hlast : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := Fin.ext (by simp)
    rwa [hlast] at h
  have hstep2 : MarkovEquiv ⟨n + (m + 1), b₁' * s₀ * b₂'⟩
      ⟨n + (m + 1),
        strandIncl (w₀ * (castAdd m b₁ * natAdd n b₂) * w₀⁻¹) * sigma (Fin.last (n + m))⟩ := by
    have hc := (IsMarkovMove.conj (b₁' * s₀ * b₂') (strandIncl w₀ * v)).markovEquiv
    have hrew : (strandIncl w₀ * v) * (b₁' * s₀ * b₂') * (strandIncl w₀ * v)⁻¹ =
        strandIncl (w₀ * (castAdd m b₁ * natAdd n b₂) * w₀⁻¹) * sigma (Fin.last (n + m)) := by
      calc
        (strandIncl w₀ * v) * (b₁' * s₀ * b₂') * (strandIncl w₀ * v)⁻¹
          = strandIncl w₀ * ((v * b₁') * s₀ * b₂') * v⁻¹ * (strandIncl w₀)⁻¹ := by group
        _ = strandIncl w₀ * ((b₁' * v) * s₀ * b₂') * v⁻¹ * (strandIncl w₀)⁻¹ := by
              rw [(hcomm (PaperLib.BraidGroup.fullDescSweep m)).symm.eq]
        _ = strandIncl w₀ * (b₁' * (v * s₀ * b₂')) * v⁻¹ * (strandIncl w₀)⁻¹ := by group
        _ = strandIncl w₀ * (b₁' * (strandIncl (natAdd n b₂) * (v * s₀))) * v⁻¹ *
              (strandIncl w₀)⁻¹ := by rw [hshift_b₂]
        _ = strandIncl w₀ * (b₁' * strandIncl (natAdd n b₂)) * (v * s₀ * v⁻¹) *
              (strandIncl w₀)⁻¹ := by group
        _ = strandIncl w₀ * (b₁' * strandIncl (natAdd n b₂)) *
              ((strandIncl w₀)⁻¹ * sigma (Fin.last (n + m)) * strandIncl w₀) *
              (strandIncl w₀)⁻¹ := by rw [hconj_s₀]
        _ = strandIncl w₀ * (b₁' * strandIncl (natAdd n b₂)) *
              (strandIncl w₀)⁻¹ * sigma (Fin.last (n + m)) := by group
        _ = strandIncl (w₀ * (castAdd m b₁ * natAdd n b₂) * w₀⁻¹) *
              sigma (Fin.last (n + m)) := by
              dsimp only [b₁']; rw [map_mul, map_mul, map_mul, map_inv]
    rw [hrew] at hc
    exact hc.symm
  exact hstep1.trans (hstep2.trans
    ((IsMarkovMove.stabilize (w₀ * (castAdd m b₁ * natAdd n b₂) * w₀⁻¹)).markovEquiv.trans
      (IsMarkovMove.conj (castAdd m b₁ * natAdd n b₂) w₀).markovEquiv))

/-- Connecting two disjoint-block braids `b₁ : BraidGroup (n + 1)` and `b₂ : BraidGroup (m + 1)`
by a single negative crossing `σ_n⁻¹` at the separating level is Markov equivalent to their
connected sum `⟨n, b₁⟩.connectedSum ⟨m, b₂⟩`. -/
theorem MarkovBraid.markovEquiv_disjointUnion_mul_sigma_inv_connectedSum {n m : ℕ}
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) :
    MarkovEquiv
      ⟨(n + 1) + m,
        castAdd m (strandIncl b₁) * natAdd (n + 1) b₂ * (sigma ⟨n, by omega⟩)⁻¹⟩
      ((⟨n, b₁⟩ : MarkovBraid).connectedSum ⟨m, b₂⟩) := by
  have h := (MarkovBraid.markovEquiv_disjointUnion_mul_sigma_connectedSum
    (BraidGroup.mirror b₁) (BraidGroup.mirror b₂)).mirror
  simpa only [MarkovBraid.mirror_mk, MarkovBraid.mirror_connectedSum, map_mul, mirror_castAdd,
    mirror_strandIncl, mirror_natAdd, mirror_sigma, BraidGroup.mirror_mirror] using h

/-- Unified sign version of the single-crossing connected-sum Markov equivalence for any unit sign
`ε : ℤˣ`. -/
theorem MarkovBraid.markovEquiv_disjointUnion_mul_sigma_zpow_connectedSum {n m : ℕ}
    (b₁ : BraidGroup (n + 1)) (b₂ : BraidGroup (m + 1)) (ε : ℤˣ) :
    MarkovEquiv
      ⟨(n + 1) + m,
        castAdd m (strandIncl b₁) * natAdd (n + 1) b₂ * sigma ⟨n, by omega⟩ ^ (ε : ℤ)⟩
      ((⟨n, b₁⟩ : MarkovBraid).connectedSum ⟨m, b₂⟩) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using MarkovBraid.markovEquiv_disjointUnion_mul_sigma_connectedSum b₁ b₂
  · simpa using MarkovBraid.markovEquiv_disjointUnion_mul_sigma_inv_connectedSum b₁ b₂

end ConnectedSumMarkov

/-! ### 2. Reduced Braid Words and Single-Use Level Destabilization -/

namespace BraidWord

open BraidGroup

section ReducedAndDestabilize

/-- A braid word `w : BraidWord n` is *reduced* if every generator level `i : Fin (n - 1)` appears
at least twice in `w`. -/
def IsReduced {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ i : Fin (n - 1), 2 ≤ w.countP (fun x ↦ decide (x.1 = i))

/-- Defining equation for `BraidWord.IsReduced`. -/
theorem isReduced_def {n : ℕ} (w : BraidWord n) :
    w.IsReduced = (∀ i : Fin (n - 1), 2 ≤ w.countP (fun x ↦ decide (x.1 = i))) := (rfl)

/-- Characterization of `BraidWord.IsReduced`: every generator level occurs at least twice. -/
@[simp, grind =]
theorem isReduced_iff {n : ℕ} (w : BraidWord n) :
    w.IsReduced ↔ ∀ i : Fin (n - 1), 2 ≤ w.countP (fun x ↦ decide (x.1 = i)) := Iff.rfl

private lemma sum_countP_level {n : ℕ} (w : BraidWord n) :
    ∑ i : Fin (n - 1), w.countP (fun x ↦ decide (x.1 = i)) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.countP_cons, List.length_cons]
    rw [Finset.sum_add_distrib, ih]
    have h1 : ∑ i : Fin (n - 1), (if decide (a.1 = i) then 1 else 0) = 1 := by simp
    omega

/-- Every reduced braid word `w : BraidWord n` has length at least `2 * (n - 1)`. -/
theorem IsReduced.two_mul_le_length {n : ℕ} {w : BraidWord n} (hw : w.IsReduced) :
    2 * (n - 1) ≤ w.length := by
  have hsum : ∑ _i : Fin (n - 1), (2 : ℕ) ≤
      ∑ i : Fin (n - 1), w.countP (fun x ↦ decide (x.1 = i)) :=
    Finset.sum_le_sum fun i _ ↦ hw i
  rw [sum_countP_level, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm] at hsum
  exact hsum

/-- On `n ≤ 1` strands, the empty braid word is vacuously reduced. -/
theorem isReduced_nil_of_le_one {n : ℕ} (hn : n ≤ 1) : IsReduced ([] : BraidWord n) := by
  intro i; exfalso; have := i.isLt; omega

/-- Positive witness on `BraidWord 2`: the `2`-strand trefoil word `[(0, 1), (0, 1), (0, 1)]` is
reduced. -/
theorem isReduced_trefoil_two : IsReduced ([(0, 1), (0, 1), (0, 1)] : BraidWord 2) := by
  intro i; have hi : i = 0 := Fin.ext (by omega); subst hi; decide

/-- Negative witness on `BraidWord 2`: the single crossing `[(0, 1)]` is not reduced. -/
theorem not_isReduced_single_sigma_zero : ¬ IsReduced ([(0, 1)] : BraidWord 2) := fun h ↦
  absurd (h (0 : Fin 1)) (by decide)

private lemma toBraid_map_cast {a b : ℕ} (h : a = b) (w : BraidWord (a + 1)) :
    BraidWord.toBraid (n := b + 1) (w.map fun y ↦ (Fin.cast h y.1, y.2)) =
      PaperLib.BraidGroup.congr (by omega : a + 1 = b + 1) w.toBraid := by
  induction w with
  | nil =>
    rw [List.map_nil, BraidWord.toBraid_nil (n := b + 1), BraidWord.toBraid_nil (n := a + 1),
      map_one]
  | cons y w ih =>
    rw [List.map_cons, toBraid_cons, toBraid_cons, ih, map_mul, map_zpow,
      PaperLib.BraidGroup.congr_sigma]

private lemma isPositive_cons_of {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {w : BraidWord n}
    (hε : ε = 1) (hw : w.IsPositive) : BraidWord.IsPositive (n := n) ((i, ε) :: w) :=
  isPositive_iff.mpr fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hε) (isPositive_iff.mp hw x)

private lemma exists_disjointUnion_of_forall_ne {n₁ n₂ : ℕ}
    (z : BraidWord ((n₁ + 1) + n₂ + 1)) (hz : ∀ x ∈ z, x.1 ≠ ⟨n₁, by omega⟩) :
    ∃ (w₁ : BraidWord (n₁ + 1)) (w₂ : BraidWord (n₂ + 1)),
      (z.IsPositive → w₁.IsPositive ∧ w₂.IsPositive) ∧
      w₁.length + w₂.length = z.length ∧
      z.toBraid = castAdd n₂ (BraidGroup.strandIncl w₁.toBraid) * natAdd (n₁ + 1) w₂.toBraid := by
  induction z with
  | nil =>
    refine ⟨[], [], fun _ ↦ ⟨isPositive_nil, isPositive_nil⟩, rfl, ?_⟩
    rw [BraidWord.toBraid_nil, BraidWord.toBraid_nil, BraidWord.toBraid_nil,
      map_one, map_one, map_one, mul_one]
  | cons a z ih =>
    have ha : a.1 ≠ ⟨n₁, by omega⟩ := hz a (List.mem_cons_self ..)
    obtain ⟨w₁, w₂, hpos, hlen, hbraid⟩ := ih fun x hx ↦ hz x (List.mem_cons_of_mem a hx)
    have hsplit_pos : BraidWord.IsPositive (n := (n₁ + 1) + n₂ + 1) (a :: z) →
        a.2 = 1 ∧ w₁.IsPositive ∧ w₂.IsPositive := fun hzp ↦
      ⟨(isPositive_iff.mp hzp) a (List.mem_cons_self ..),
        hpos (isPositive_iff.mpr fun x hx ↦ (isPositive_iff.mp hzp) x (List.mem_cons_of_mem a hx))⟩
    by_cases hlt : (a.1 : ℕ) < n₁
    · refine ⟨(⟨a.1, hlt⟩, a.2) :: w₁, w₂,
        fun hzp ↦ let ⟨ha1, h1, h2⟩ := hsplit_pos hzp; ⟨isPositive_cons_of ha1 h1, h2⟩,
        by simp only [List.length_cons]; omega, ?_⟩
      rw [toBraid_cons, hbraid, toBraid_cons, map_mul, map_mul, map_zpow, map_zpow,
        strandIncl_sigma, castAdd_sigma, mul_assoc]
      have hcast : Fin.castAdd n₂ (⟨(a.1 : ℕ), hlt⟩ : Fin n₁).castSucc = a.1 := Fin.ext (by simp)
      rw [hcast]
    · have hgt : n₁ + 1 ≤ (a.1 : ℕ) := by
        have hne : (a.1 : ℕ) ≠ n₁ := fun h ↦ ha (Fin.ext h)
        omega
      refine ⟨w₁, (⟨(a.1 : ℕ) - (n₁ + 1), by have := a.1.isLt; omega⟩, a.2) :: w₂,
        fun hzp ↦ let ⟨ha1, h1, h2⟩ := hsplit_pos hzp; ⟨h1, isPositive_cons_of ha1 h2⟩,
        by simp only [List.length_cons]; omega, ?_⟩
      let s : BraidGroup (n₂ + 1) :=
        sigma (n := n₂ + 1) (⟨(a.1 : ℕ) - (n₁ + 1), by have := a.1.isLt; omega⟩ : Fin n₂) ^
          (a.2 : ℤ)
      have hs : natAdd (n₁ + 1) s = sigma a.1 ^ (a.2 : ℤ) := by
        dsimp only [s]; rw [map_zpow, natAdd_sigma]; congr 2; exact Fin.ext (by simp; omega)
      have hcomm := commute_castAdd_strandIncl_natAdd_succ (m := n₂) w₁.toBraid s
      rw [toBraid_cons, hbraid, toBraid_cons, map_mul, ← mul_assoc, ← hs,
        hcomm.symm.eq, mul_assoc]

/-- If a braid word `w : BraidWord (m + 1)` closes to a knot, then every generator level
`i : Fin m` appears at least once in `w`. -/
theorem one_le_countP_of_isKnot {m : ℕ} {w : BraidWord (m + 1)}
    (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    1 ≤ w.countP (fun x ↦ decide (x.1 = i)) := by
  by_contra hlt
  have hzero : w.countP (fun x ↦ decide (x.1 = i)) = 0 := by omega
  have hall : ∀ x ∈ w, x.1 ≠ i := fun x hx heq ↦ by
    have hfalse := List.countP_eq_zero.mp hzero x hx; simp [heq] at hfalse
  set n₁ : ℕ := i.val
  set n₂ : ℕ := m - 1 - i.val
  have hm : (n₁ + 1) + n₂ = m := by have := i.isLt; omega
  let z : BraidWord ((n₁ + 1) + n₂ + 1) := w.map fun y ↦ (Fin.cast hm.symm y.1, y.2)
  have hz_ne : ∀ y ∈ z, y.1 ≠ ⟨n₁, by omega⟩ := fun y hy heq ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    exact hall y₀ hy₀ (Fin.ext (by simpa [n₁] using congrArg Fin.val heq))
  obtain ⟨w₁, w₂, -, -, hbraid⟩ := exists_disjointUnion_of_forall_ne z hz_ne
  have hmk : (⟨m, w.toBraid⟩ : MarkovBraid) =
      MarkovBraid.disjointUnion ⟨n₁, w₁.toBraid⟩ ⟨n₂, w₂.toBraid⟩ := by
    rw [PaperLib.MarkovBraid.congr hm.symm w.toBraid, ← toBraid_map_cast hm.symm w, hbraid,
      MarkovBraid.disjointUnion_mk]
  exact MarkovBraid.not_isKnot_disjointUnion ⟨n₁, w₁.toBraid⟩ ⟨n₂, w₂.toBraid⟩ (hmk ▸ hk)

/-- **Single-use level destabilization into a connected sum**: if a braid word
`w : BraidWord (m + 1)` uses some generator level `i : Fin m` exactly once, then `w` is Markov
equivalent to the connected sum of a bottom word `w₁ : BraidWord (i.val + 1)` and a top word
`w₂ : BraidWord ((m - 1 - i.val) + 1)`, preserving positivity and satisfying
`w₁.length + w₂.length + 1 = w.length`. -/
theorem exists_markovEquiv_connectedSum_of_countP_eq_one {m : ℕ} {w : BraidWord (m + 1)}
    {i : Fin m} (hc : w.countP (fun x ↦ decide (x.1 = i)) = 1) :
    ∃ (w₁ : BraidWord (i.val + 1)) (w₂ : BraidWord ((m - 1 - i.val) + 1)),
      (w.IsPositive → w₁.IsPositive ∧ w₂.IsPositive) ∧
      w₁.length + w₂.length + 1 = w.length ∧
      MarkovEquiv ⟨m, w.toBraid⟩
        ((⟨i.val, w₁.toBraid⟩ : MarkovBraid).connectedSum ⟨m - 1 - i.val, w₂.toBraid⟩) := by
  have hm : (i.val + 1) + (m - 1 - i.val) = m := by have := i.isLt; omega
  set n₁ : ℕ := i.val
  set n₂ : ℕ := m - 1 - i.val
  have hpos_c : 0 < w.countP (fun x ↦ decide (x.1 = i)) := by omega
  obtain ⟨x, hxw, hxi⟩ := List.countP_pos_iff.mp hpos_c
  have hxi' : x.1 = i := of_decide_eq_true hxi
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hxw
  simp only [List.countP_append, List.countP_cons, hxi, ↓reduceIte] at hc
  have hvu0 : (v ++ u).countP (fun y ↦ decide (y.1 = i)) = 0 := by
    rw [List.countP_append]; omega
  have hvu_ne : ∀ y ∈ v ++ u, y.1 ≠ i := fun y hy heq ↦ by
    have hfalse := List.countP_eq_zero.mp hvu0 y hy; simp [heq] at hfalse
  let z : BraidWord ((n₁ + 1) + n₂ + 1) := (v ++ u).map fun y ↦ (Fin.cast hm.symm y.1, y.2)
  have hz_ne : ∀ y ∈ z, y.1 ≠ ⟨n₁, by omega⟩ := fun y hy heq ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    exact hvu_ne y₀ hy₀ (Fin.ext (by simpa [n₁] using congrArg Fin.val heq))
  obtain ⟨w₁, w₂, hpos_z, hlen_z, hbraid_z⟩ := exists_disjointUnion_of_forall_ne z hz_ne
  refine ⟨w₁, w₂, ?_, ?_, ?_⟩
  · intro hwpos
    refine hpos_z (isPositive_iff.mpr fun y hy ↦ ?_)
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hy₀ with hy₀v | hy₀u
    · exact (isPositive_iff.mp hwpos) y₀ (List.mem_append_right _ (List.mem_cons_of_mem x hy₀v))
    · exact (isPositive_iff.mp hwpos) y₀ (List.mem_append_left _ hy₀u)
  · have hzlen : z.length = (v ++ u).length := List.length_map _
    simp only [List.length_append, List.length_cons] at hzlen hlen_z ⊢; omega
  · let u' : BraidWord (m + 1) := u
    let v' : BraidWord (m + 1) := v
    let vu' : BraidWord (m + 1) := v' ++ u'
    have hrot : MarkovEquiv ⟨m, BraidWord.toBraid (n := m + 1) (u' ++ x :: v')⟩
        ⟨m, vu'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ)⟩ := by
      have hc' := (IsMarkovMove.conj (vu'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ))
        (u'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ))).markovEquiv
      have heq : (u'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ)) *
          (vu'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ)) *
          (u'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ))⁻¹ =
          BraidWord.toBraid (n := m + 1) (u' ++ x :: v') := by
        dsimp only [vu']
        rw [toBraid_append (n := m + 1) v' u', toBraid_append (n := m + 1) u' (x :: v'),
          toBraid_cons (n := m + 1) x v', hxi']
        group
      rwa [heq] at hc'
    refine hrot.trans ?_
    rw [PaperLib.MarkovBraid.congr hm.symm (vu'.toBraid * sigma (n := m + 1) i ^ (x.2 : ℤ)),
      map_mul, map_zpow, ← toBraid_map_cast hm.symm vu', hbraid_z,
      PaperLib.BraidGroup.congr_sigma]
    have hi_cast : Fin.cast (congrArg (· - 1) (by omega : m + 1 = (n₁ + 1) + n₂ + 1)) i =
        ⟨n₁, by omega⟩ := Fin.ext (by simp [n₁])
    rw [hi_cast]
    exact MarkovBraid.markovEquiv_disjointUnion_mul_sigma_zpow_connectedSum
      w₁.toBraid w₂.toBraid x.2

/-- **Single-use level destabilization on `m + 2` strands**: if a braid word `w : BraidWord (m + 2)`
uses some generator level `i : Fin (m + 1)` exactly once, then `w` is Markov equivalent to a braid
word `w' : BraidWord (m + 1)` on one fewer strand with `w'.length + 1 = w.length`, preserving
positivity. -/
theorem exists_markovEquiv_of_countP_eq_one {m : ℕ} {w : BraidWord (m + 2)}
    {i : Fin (m + 1)} (hc : w.countP (fun x ↦ decide (x.1 = i)) = 1) :
    ∃ w' : BraidWord (m + 1),
      (w.IsPositive → w'.IsPositive) ∧
      w'.length + 1 = w.length ∧
      MarkovEquiv ⟨m + 1, w.toBraid⟩ ⟨m, w'.toBraid⟩ := by
  obtain ⟨w₁, w₂, hpos, hlen, hmeq⟩ := exists_markovEquiv_connectedSum_of_countP_eq_one hc
  have hm : i.val + (m + 1 - 1 - i.val) = m := by have := i.isLt; omega
  let w' : BraidWord (m + 1) := (w₁.connectedSum w₂).map fun y ↦ (Fin.cast hm y.1, y.2)
  refine ⟨w', ?_, ?_, ?_⟩
  · intro hwpos
    obtain ⟨h1, h2⟩ := hpos hwpos
    refine isPositive_iff.mpr fun y hy ↦ ?_
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    rw [connectedSum_def, List.mem_append] at hy₀
    rcases hy₀ with hy₁ | hy₂
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy₁; exact (isPositive_iff.mp h1) a ha
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy₂; exact (isPositive_iff.mp h2) a ha
  · have hlen' : w'.length = (w₁.connectedSum w₂).length := List.length_map _
    rw [hlen', length_connectedSum]; exact hlen
  · refine hmeq.trans ?_
    rw [MarkovBraid.connectedSum_mk, ← toBraid_connectedSum,
      PaperLib.MarkovBraid.congr hm (w₁.connectedSum w₂).toBraid, ← toBraid_map_cast hm]

/-- **Minimal-length closed braid knots are unknotted**: every braid word `w : BraidWord (m + 1)`
closing to a knot with `w.length = m` is Markov equivalent to the trivial `1`-strand braid
`⟨0, 1⟩`. -/
theorem markovEquiv_one_of_length_eq :
    ∀ {m : ℕ} {w : BraidWord (m + 1)},
      (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot → w.length = m →
      MarkovEquiv ⟨m, w.toBraid⟩ ⟨0, 1⟩
  | 0, w, _, _ => by rw [BraidGroup.eq_one_of_le_one le_rfl w.toBraid]
  | m + 1, w, hk, hlen => by
    have hge : ∀ i : Fin (m + 1), 1 ≤ w.countP (fun x ↦ decide (x.1 = i)) :=
      one_le_countP_of_isKnot hk
    have hsum : ∑ i : Fin (m + 1), w.countP (fun x ↦ decide (x.1 = i)) = m + 1 :=
      (sum_countP_level w).trans hlen
    have h0 : w.countP (fun x ↦ decide (x.1 = (0 : Fin (m + 1)))) = 1 := by
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)), (1 : ℕ) ≤
          ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
            w.countP (fun x ↦ decide (x.1 = i)) :=
        Finset.sum_le_sum fun i _ ↦ hge i
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin (m + 1) ↦ w.countP (fun x ↦ decide (x.1 = i))) (Finset.mem_univ 0)
      rw [hsum] at hsplit
      have hcard : (Finset.univ.erase (0 : Fin (m + 1))).card = m := by simp
      simp only [Finset.sum_const, hcard, smul_eq_mul, mul_one] at hrest
      have hge0 := hge 0
      omega
    obtain ⟨w', -, hlen', hmeq⟩ := exists_markovEquiv_of_countP_eq_one h0
    exact hmeq.trans (markovEquiv_one_of_length_eq (hmeq.isKnot_iff.mp hk) (by omega))

/-- Every braid word `w : BraidWord (m + 1)` closing to a knot is Markov equivalent to a reduced
braid word `w' : BraidWord (m' + 1)` with `m' ≤ m`, preserving positivity and preserving the
difference `w.length - m`. -/
theorem exists_markovEquiv_isReduced :
    ∀ {m : ℕ} {w : BraidWord (m + 1)},
      (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot →
      ∃ (m' : ℕ) (w' : BraidWord (m' + 1)),
        m' ≤ m ∧ (w.IsPositive → w'.IsPositive) ∧ w'.IsReduced ∧
          w'.length + (m - m') = w.length ∧
          (⟨m', w'.toBraid⟩ : MarkovBraid).IsKnot ∧
          MarkovEquiv ⟨m, w.toBraid⟩ ⟨m', w'.toBraid⟩
  | 0, w, hk =>
    ⟨0, w, le_rfl, id, fun i ↦ Fin.elim0 i, by simp, hk, MarkovEquiv.refl _⟩
  | m + 1, w, hk => by
    by_cases hred : w.IsReduced
    · exact ⟨m + 1, w, le_rfl, id, hred, by simp, hk, MarkovEquiv.refl _⟩
    · rw [isReduced_iff] at hred; push Not at hred
      obtain ⟨i, hi⟩ := hred
      have hge := one_le_countP_of_isKnot hk i
      have hc1 : w.countP (fun x ↦ decide (x.1 = i)) = 1 := by omega
      obtain ⟨w₁, hpos₁, hlen₁, hmeq₁⟩ := exists_markovEquiv_of_countP_eq_one hc1
      obtain ⟨m', w', hm', hpos', hred', hlen', hk', hmeq'⟩ :=
        exists_markovEquiv_isReduced (hmeq₁.isKnot_iff.mp hk)
      exact ⟨m', w', by omega, fun hw ↦ hpos' (hpos₁ hw), hred', by omega, hk',
        hmeq₁.trans hmeq'⟩

/-- Every positive braid word `w : BraidWord (m + 1)` closing to a knot is Markov equivalent to a
reduced positive braid word `w' : BraidWord (m' + 1)` closing to a knot with `m' ≤ m` and
`w'.length + (m - m') = w.length`. -/
theorem IsPositive.exists_markovEquiv_isReduced {m : ℕ} {w : BraidWord (m + 1)}
    (hw : w.IsPositive) (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) :
    ∃ (m' : ℕ) (w' : BraidWord (m' + 1)),
      m' ≤ m ∧ w'.IsPositive ∧ w'.IsReduced ∧
        w'.length + (m - m') = w.length ∧
        (⟨m', w'.toBraid⟩ : MarkovBraid).IsKnot ∧
        MarkovEquiv ⟨m, w.toBraid⟩ ⟨m', w'.toBraid⟩ := by
  obtain ⟨m', w', hm', hpos, hred, hlen, hk', hmeq⟩ := BraidWord.exists_markovEquiv_isReduced hk
  exact ⟨m', w', hm', hpos hw, hred, hlen, hk', hmeq⟩

end ReducedAndDestabilize

end BraidWord

/-! ### 3. Cyclic-Shift Length-Drop Theorem for Full Cycles in `Equiv.Perm (Fin (m + 1))` -/

section PermCyclicShift

open BraidGroup Equiv Equiv.Perm

private def topStep {m : ℕ} (π : Perm (Fin (m + 2))) : Perm (Fin (m + 2)) :=
  if h : (π⁻¹ (Fin.last (m + 1))).val < m + 1 then
    let s := transposition (n := m + 2) ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩
    s * π * s
  else π

private lemma topStep_of_lt {m : ℕ} {π : Perm (Fin (m + 2))}
    (h : (π⁻¹ (Fin.last (m + 1))).val < m + 1) :
    topStep π = transposition (n := m + 2) ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩ * π *
      transposition (n := m + 2) ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩ := by
  unfold topStep; split_ifs; rfl

private lemma transposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (transposition (n := n) i)⁻¹ = transposition i :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self i)

private lemma strand_last_eq (m : ℕ) :
    strand (n := m + 2) (Fin.last m) = (Fin.last m).castSucc := Fin.ext (by simp)

private lemma strandSucc_last_eq (m : ℕ) :
    strandSucc (n := m + 2) (Fin.last m) = Fin.last (m + 1) := Fin.ext (by simp)

private lemma transposition_last_apply_last (m : ℕ) :
    transposition (n := m + 2) (Fin.last m) (Fin.last (m + 1)) = (Fin.last m).castSucc := by
  rw [← strandSucc_last_eq m, transposition_apply_strandSucc, strand_last_eq m]

private lemma transposition_last_apply_castSucc_last (m : ℕ) :
    transposition (n := m + 2) (Fin.last m) (Fin.last m).castSucc = Fin.last (m + 1) := by
  rw [← strand_last_eq m, transposition_apply_strand, strandSucc_last_eq m]

private lemma orbitCount_topStep {m : ℕ} (π : Perm (Fin (m + 2))) :
    orbitCount (topStep π) = orbitCount π := by
  unfold topStep; split_ifs with h
  · set s := transposition (n := m + 2) ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩
    rw [show s * π * s = s * π * s⁻¹ from by rw [transposition_inv], orbitCount_conj]
  · rfl

private lemma orbitCount_iterate_topStep {m : ℕ} (π : Perm (Fin (m + 2))) (t : ℕ) :
    orbitCount (topStep^[t] π) = orbitCount π := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', orbitCount_topStep, ih]

private lemma val_inv_last_lt_of_orbitCount_eq_one {m : ℕ} {π : Perm (Fin (m + 2))}
    (hcyc : orbitCount π = 1) : (π⁻¹ (Fin.last (m + 1))).val < m + 1 := by
  by_contra hge
  have heq : π⁻¹ (Fin.last (m + 1)) = Fin.last (m + 1) :=
    Fin.ext (by have := (π⁻¹ (Fin.last (m + 1))).isLt; rw [Fin.val_last]; omega)
  have hfix : π (Fin.last (m + 1)) = Fin.last (m + 1) :=
    ((π.apply_symm_apply (Fin.last (m + 1))).symm.trans (congrArg π heq)).symm
  have hsc : π.SameCycle (Fin.last (m + 1)) (0 : Fin (m + 2)) :=
    (orbitCount_le_one_iff.mp (by omega)) (Fin.last (m + 1)) 0
  have hval := congrArg Fin.val (hsc.eq_of_left hfix)
  simp at hval

private lemma isRightDescent_topStep_index {m : ℕ} {π : Perm (Fin (m + 2))}
    (h : (π⁻¹ (Fin.last (m + 1))).val < m + 1) :
    (permCoxeterSystem (m + 2)).IsRightDescent π ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩ := by
  rw [isRightDescent_permCoxeterSystem_iff]
  set i : Fin (m + 1) := ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩
  have hst : strand (n := m + 2) i = π⁻¹ (Fin.last (m + 1)) := Fin.ext (by simp [i])
  have hval : π (strand (n := m + 2) i) = Fin.last (m + 1) := by
    rw [hst]; exact π.apply_symm_apply _
  have hne : π (strandSucc (n := m + 2) i) ≠ Fin.last (m + 1) :=
    hval ▸ π.injective.ne (strand_ne_strandSucc (n := m + 2) i).symm
  rw [hval]; exact lt_of_le_of_ne (Fin.le_last _) hne

private lemma length_topStep_le {m : ℕ} (π : Perm (Fin (m + 2))) :
    (permCoxeterSystem (m + 2)).length (topStep π) ≤ (permCoxeterSystem (m + 2)).length π := by
  by_cases h : (π⁻¹ (Fin.last (m + 1))).val < m + 1
  · rw [topStep_of_lt h]
    set i : Fin (m + 1) := ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩
    have h1 : (permCoxeterSystem (m + 2)).length (π * transposition i) + 1 =
        (permCoxeterSystem (m + 2)).length π := by
      have h := (permCoxeterSystem (m + 2)).isRightDescent_iff.mp (isRightDescent_topStep_index h)
      rw [permCoxeterSystem_simple] at h; omega
    have h2 := (permCoxeterSystem (m + 2)).length_mul_le
      ((permCoxeterSystem (m + 2)).simple i) (π * transposition i)
    rw [CoxeterSystem.length_simple, permCoxeterSystem_simple] at h2
    rw [mul_assoc]; omega
  · unfold topStep; split_ifs; exact le_rfl

private lemma length_iterate_topStep_le {m : ℕ} (π : Perm (Fin (m + 2))) (t : ℕ) :
    (permCoxeterSystem (m + 2)).length (topStep^[t] π) ≤ (permCoxeterSystem (m + 2)).length π := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [Function.iterate_succ_apply']; exact (length_topStep_le _).trans ih

private lemma exists_iterate_topStep_inv_last {m : ℕ} :
    ∀ (d : ℕ) (π : Perm (Fin (m + 3))),
      orbitCount π = 1 → (m + 1) - (π⁻¹ (Fin.last (m + 2))).val = d →
      ∃ r : ℕ, (topStep^[r] π)⁻¹ (Fin.last (m + 2)) = (Fin.last (m + 1)).castSucc
  | 0, π, hcyc, hd => by
    have hlt : (π⁻¹ (Fin.last (m + 2))).val < m + 2 :=
      val_inv_last_lt_of_orbitCount_eq_one hcyc
    exact ⟨0, Fin.ext (by rw [Function.iterate_zero_apply, Fin.val_castSucc, Fin.val_last]; omega)⟩
  | d + 1, π, hcyc, hd => by
    have hlt : (π⁻¹ (Fin.last (m + 2))).val < m + 2 :=
      val_inv_last_lt_of_orbitCount_eq_one hcyc
    set k : ℕ := (π⁻¹ (Fin.last (m + 2))).val
    set i : Fin (m + 2) := ⟨k, hlt⟩
    have hstep : topStep π = transposition (n := m + 3) i * π * transposition i :=
      topStep_of_lt hlt
    have hs_last : transposition (n := m + 3) i (Fin.last (m + 2)) = Fin.last (m + 2) := by
      rw [transposition_eq_swap]
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff, i] <;> omega
    have hinv_step : (topStep π)⁻¹ (Fin.last (m + 2)) = strandSucc (n := m + 3) i := by
      rw [hstep, mul_inv_rev, mul_inv_rev, transposition_inv, Perm.mul_apply,
        Perm.mul_apply, hs_last]
      have hst : π⁻¹ (Fin.last (m + 2)) = strand (n := m + 3) i := Fin.ext (by simp [i, k])
      rw [hst, transposition_apply_strand]
    have hd' : (m + 1) - ((topStep π)⁻¹ (Fin.last (m + 2))).val = d := by
      rw [hinv_step, val_strandSucc]; simp only [i]; omega
    obtain ⟨r, hr⟩ := exists_iterate_topStep_inv_last d (topStep π)
      (by rw [orbitCount_topStep, hcyc]) hd'
    exact ⟨r + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma length_permStrandIncl_mul_last {m : ℕ} (u : Perm (Fin (m + 2))) :
    (permCoxeterSystem (m + 3)).length
        (permStrandIncl u * transposition (Fin.last (m + 1))) =
      (permCoxeterSystem (m + 2)).length u + 1 := by
  have hnot :
      ¬ (permCoxeterSystem (m + 3)).IsRightDescent (permStrandIncl u) (Fin.last (m + 1)) := by
    rw [isRightDescent_permCoxeterSystem_iff, strand_last_eq (m + 1), strandSucc_last_eq (m + 1),
      permStrandIncl_apply_castSucc, permStrandIncl_apply_last]
    exact not_lt.mpr (Fin.le_last _)
  have hlen := (permCoxeterSystem (m + 3)).not_isRightDescent_iff.mp hnot
  rwa [permCoxeterSystem_simple, length_permStrandIncl] at hlen

private lemma length_last_mul_permStrandIncl {m : ℕ} (u : Perm (Fin (m + 2))) :
    (permCoxeterSystem (m + 3)).length
        (transposition (Fin.last (m + 1)) * permStrandIncl u) =
      (permCoxeterSystem (m + 2)).length u + 1 := by
  have hnot :
      ¬ (permCoxeterSystem (m + 3)).IsLeftDescent (permStrandIncl u) (Fin.last (m + 1)) := by
    rw [isLeftDescent_permCoxeterSystem_iff, strand_last_eq (m + 1), strandSucc_last_eq (m + 1),
      ← map_inv, permStrandIncl_apply_castSucc, permStrandIncl_apply_last]
    exact not_lt.mpr (Fin.le_last _)
  have hlen := (permCoxeterSystem (m + 3)).not_isLeftDescent_iff.mp hnot
  rw [permCoxeterSystem_simple, length_permStrandIncl] at hlen; omega

private lemma topStep_permStrandIncl_mul_last {m : ℕ} (u : Perm (Fin (m + 2))) :
    topStep (permStrandIncl u * transposition (Fin.last (m + 1))) =
      transposition (Fin.last (m + 1)) * permStrandIncl u := by
  let s : Perm (Fin (m + 3)) := transposition (Fin.last (m + 1))
  have hinv : (permStrandIncl u * s)⁻¹ (Fin.last (m + 2)) = (Fin.last (m + 1)).castSucc := by
    dsimp only [s]
    rw [mul_inv_rev, transposition_inv, Perm.mul_apply, ← map_inv, permStrandIncl_apply_last,
      transposition_last_apply_last (m + 1)]
  have hlt : ((permStrandIncl u * s)⁻¹ (Fin.last (m + 2))).val < m + 2 := by rw [hinv]; simp
  have hi : (⟨((permStrandIncl u * s)⁻¹ (Fin.last (m + 2))).val, hlt⟩ : Fin (m + 2)) =
      Fin.last (m + 1) := by
    apply Fin.ext
    change ((permStrandIncl u * s)⁻¹ (Fin.last (m + 2))).val = (Fin.last (m + 1)).val
    rw [hinv]; simp
  rw [topStep_of_lt hlt, hi, mul_assoc, mul_assoc, transposition_mul_self, mul_one]

private lemma exists_iterate_topStep_lift_step {m : ℕ} {u : Perm (Fin (m + 2))}
    (hcyc : orbitCount u = 1) :
    ∃ N : ℕ,
      topStep^[N] (transposition (Fin.last (m + 1)) * permStrandIncl u) =
        transposition (Fin.last (m + 1)) * permStrandIncl (topStep u) := by
  let sLast : Perm (Fin (m + 3)) := transposition (Fin.last (m + 1))
  have hku : (u⁻¹ (Fin.last (m + 1))).val < m + 1 := val_inv_last_lt_of_orbitCount_eq_one hcyc
  let k : Fin (m + 1) := ⟨(u⁻¹ (Fin.last (m + 1))).val, hku⟩
  have hu_step : topStep u = transposition k * u * transposition k := topStep_of_lt hku
  have hinv : (sLast * permStrandIncl u)⁻¹ (Fin.last (m + 2)) =
      (u⁻¹ (Fin.last (m + 1))).castSucc := by
    dsimp only [sLast]
    rw [mul_inv_rev, transposition_inv, Perm.mul_apply, transposition_last_apply_last (m + 1),
      ← map_inv, permStrandIncl_apply_castSucc]
  have hk_lt : ((sLast * permStrandIncl u)⁻¹ (Fin.last (m + 2))).val < m + 2 := by
    rw [hinv, Fin.val_castSucc]; omega
  have hki : (⟨((sLast * permStrandIncl u)⁻¹ (Fin.last (m + 2))).val, hk_lt⟩ : Fin (m + 2)) =
      k.castSucc := by
    apply Fin.ext
    change ((sLast * permStrandIncl u)⁻¹ (Fin.last (m + 2))).val = k.castSucc.val
    rw [hinv, Fin.val_castSucc]; rfl
  have hstep1 : topStep (sLast * permStrandIncl u) =
      transposition k.castSucc * (sLast * permStrandIncl u) * transposition k.castSucc := by
    rw [topStep_of_lt hk_lt, hki]
  by_cases hkm : k.val < m
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one, hstep1, hu_step, map_mul, map_mul, permStrandIncl_transposition]
    have hcomm : transposition (n := m + 3) k.castSucc * sLast =
        sLast * transposition k.castSucc :=
      transposition_mul_transposition_comm (Or.inl (by simp; omega))
    calc
      transposition k.castSucc * (sLast * permStrandIncl u) * transposition k.castSucc
        = (transposition k.castSucc * sLast) * permStrandIncl u * transposition k.castSucc := by
            simp only [mul_assoc]
      _ = (sLast * transposition k.castSucc) * permStrandIncl u * transposition k.castSucc := by
            rw [hcomm]
      _ = sLast * (transposition k.castSucc * permStrandIncl u * transposition k.castSucc) := by
            simp only [mul_assoc]
  · have hkeq : k = Fin.last m := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    have huk : u (Fin.last m).castSucc = Fin.last (m + 1) := by
      have h1 : (Fin.last m).castSucc = u⁻¹ (Fin.last (m + 1)) := by
        apply Fin.ext
        have hkval : k.val = m := by rw [hkeq, Fin.val_last]
        rw [Fin.val_castSucc, Fin.val_last]; exact hkval.symm
      rw [h1]; exact u.apply_symm_apply _
    have hmid : topStep (sLast * permStrandIncl u) = permStrandIncl (topStep u) * sLast := by
      rw [hstep1, hu_step, map_mul, map_mul, permStrandIncl_transposition, hkeq]
      ext x; simp only [Perm.mul_apply]
      have h1_last : transposition (n := m + 3) (Fin.last m).castSucc (Fin.last (m + 2)) =
          Fin.last (m + 2) := by
        rw [← permStrandIncl_transposition, permStrandIncl_apply_last]
      have h3_pen : transposition (n := m + 3) (Fin.last m).castSucc (Fin.last (m + 1)).castSucc =
          (Fin.last m).castSucc.castSucc := by
        rw [← permStrandIncl_transposition, permStrandIncl_apply_castSucc,
          transposition_last_apply_last m]
      refine Fin.lastCases ?_ (fun y ↦ ?_) x
      · rw [h1_last, permStrandIncl_apply_last, transposition_last_apply_last (m + 1), h3_pen,
          permStrandIncl_apply_castSucc, huk, h3_pen]
      · refine Fin.lastCases ?_ (fun z ↦ ?_) y
        · rw [h3_pen, permStrandIncl_apply_castSucc, huk,
            transposition_last_apply_castSucc_last (m + 1), h1_last, permStrandIncl_apply_last,
            h1_last]
        · have hsL_fix : ∀ a : Fin (m + 2), a ≠ Fin.last (m + 1) →
              sLast a.castSucc = a.castSucc := fun a ha ↦ by
            dsimp only [sLast]; rw [transposition_eq_swap]
            have halt : a.val < m + 1 := by
              have := a.isLt; have : a.val ≠ m + 1 := fun h ↦ ha (Fin.ext h); omega
            apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
          rw [hsL_fix z.castSucc (Fin.castSucc_ne_last z), ← permStrandIncl_transposition,
            permStrandIncl_apply_castSucc, permStrandIncl_apply_castSucc]
          have hw_ne : u (transposition (n := m + 2) (Fin.last m) z.castSucc) ≠
              Fin.last (m + 1) := fun hw ↦ by
            have hinj := u.injective (hw.trans huk.symm)
            have h' := congrArg (transposition (n := m + 2) (Fin.last m)) hinj
            rw [← Perm.mul_apply, transposition_mul_self, Perm.one_apply,
              transposition_last_apply_castSucc_last m] at h'
            exact Fin.castSucc_ne_last z h'
          rw [hsL_fix _ hw_ne]
    refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_one, hmid, topStep_permStrandIncl_mul_last]

private lemma exists_iterate_topStep_lift {m : ℕ} {u : Perm (Fin (m + 2))}
    (hcyc : orbitCount u = 1) (t : ℕ) :
    ∃ N : ℕ,
      topStep^[N] (transposition (Fin.last (m + 1)) * permStrandIncl u) =
        transposition (Fin.last (m + 1)) * permStrandIncl (topStep^[t] u) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ :=
      exists_iterate_topStep_lift_step (by rw [orbitCount_iterate_topStep u t, hcyc])
    exact ⟨N₂ + N₁, by rw [Function.iterate_add_apply, hN₁, hN₂, Function.iterate_succ_apply']⟩

private lemma exists_length_iterate_topStep_lt :
    ∀ {m : ℕ} {π : Perm (Fin (m + 2))},
      orbitCount π = 1 → m + 1 < (permCoxeterSystem (m + 2)).length π →
      ∃ t : ℕ,
        (permCoxeterSystem (m + 2)).length (topStep^[t] π) <
          (permCoxeterSystem (m + 2)).length π
  | 0, π, _, hlen => by
    exfalso
    rw [permCoxeterSystem_length_eq_card_inversion] at hlen
    have hcard :
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 < p.2 ∧ π p.2 < π p.1).card ≤ 1 := by
      refine (Finset.card_le_card (t := {(⟨0, by decide⟩, ⟨1, by decide⟩)}) ?_).trans (by simp)
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff] at hab ⊢
      have := a.isLt; have := b.isLt; omega
    have hcard' :
        (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 < p.2 ∧ π p.2 < π p.1).card > 1 := by
      convert hlen
    omega
  | m + 1, π, hcyc, hlen => by
    obtain ⟨r, hr⟩ := exists_iterate_topStep_inv_last
      ((m + 1) - (π⁻¹ (Fin.last (m + 2))).val) π hcyc rfl
    set π₁ : Perm (Fin (m + 3)) := topStep^[r] π
    by_cases hlt₁ : (permCoxeterSystem (m + 3)).length π₁ <
        (permCoxeterSystem (m + 3)).length π
    · exact ⟨r, hlt₁⟩
    · have hlen₁ : (permCoxeterSystem (m + 3)).length π₁ =
          (permCoxeterSystem (m + 3)).length π :=
        le_antisymm (length_iterate_topStep_le π r) (not_lt.mp hlt₁)
      have hcyc₁ : orbitCount π₁ = 1 := by rw [orbitCount_iterate_topStep π r, hcyc]
      let sLast : Perm (Fin (m + 3)) := transposition (Fin.last (m + 1))
      have hfix : (π₁ * sLast) (Fin.last (m + 2)) = Fin.last (m + 2) := by
        dsimp only [sLast]
        rw [Perm.mul_apply, transposition_last_apply_last (m + 1), ← hr]
        exact π₁.apply_symm_apply _
      obtain ⟨τ, hτ⟩ := exists_permStrandIncl_eq_of_apply_last hfix
      have hπ₁ : π₁ = permStrandIncl τ * sLast := by
        rw [hτ, mul_assoc, transposition_mul_self, mul_one]
      have hcyc_τ : orbitCount τ = 1 := by
        have h1 := orbitCount_permStrandIncl τ
        have h2 : orbitCount (permStrandIncl τ * sLast) + 1 = orbitCount (permStrandIncl τ) := by
          have hsw : sLast = Equiv.swap (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) := by
            dsimp only [sLast]
            rw [transposition_eq_swap, strand_last_eq (m + 1), strandSucc_last_eq (m + 1)]
          rw [hsw]
          exact orbitCount_mul_swap_add_one (permStrandIncl_apply_last τ) (Fin.castSucc_ne_last _)
        rw [← hπ₁, hcyc₁] at h2; omega
      have hlen_τ : m + 1 < (permCoxeterSystem (m + 2)).length τ := by
        have h1 := length_permStrandIncl_mul_last τ
        change (permCoxeterSystem (m + 3)).length (permStrandIncl τ * sLast) = _ at h1
        rw [← hπ₁, hlen₁] at h1
        have hlen' : m + 2 < (permCoxeterSystem (m + 3)).length π := hlen
        omega
      obtain ⟨t, ht⟩ := exists_length_iterate_topStep_lt hcyc_τ hlen_τ
      obtain ⟨N, hN⟩ := exists_iterate_topStep_lift hcyc_τ t
      refine ⟨N + 1 + r, ?_⟩
      have hstep : topStep^[N + 1 + r] π = sLast * permStrandIncl (topStep^[t] τ) := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
        change topStep^[N] (topStep π₁) = _
        rw [hπ₁, topStep_permStrandIncl_mul_last, hN]
      change (permCoxeterSystem (m + 3)).length (topStep^[N + 1 + r] π) <
        (permCoxeterSystem (m + 3)).length π
      rw [hstep, length_last_mul_permStrandIncl, ← hlen₁, hπ₁, length_permStrandIncl_mul_last]
      omega

private lemma ofPerm_topStep_of_length_eq {m : ℕ} {π : Perm (Fin (m + 2))}
    (h : (π⁻¹ (Fin.last (m + 1))).val < m + 1)
    (heq : (permCoxeterSystem (m + 2)).length (topStep π) =
      (permCoxeterSystem (m + 2)).length π) :
    sigma (n := m + 2) ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩ * ofPerm π *
        (sigma (n := m + 2) ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩)⁻¹ =
      ofPerm (topStep π) := by
  let i : Fin (m + 1) := ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩
  have hstep : topStep π = transposition (n := m + 2) i * π * transposition i := topStep_of_lt h
  have hrd := isRightDescent_topStep_index h
  have hlen1 : (permCoxeterSystem (m + 2)).length (π * transposition i) + 1 =
      (permCoxeterSystem (m + 2)).length π := by
    have h1 := (permCoxeterSystem (m + 2)).isRightDescent_iff.mp hrd
    rw [permCoxeterSystem_simple] at h1; omega
  have hadd : (permCoxeterSystem (m + 2)).length (transposition i * (π * transposition i)) =
      (permCoxeterSystem (m + 2)).length (transposition i) +
        (permCoxeterSystem (m + 2)).length (π * transposition i) := by
    rw [← mul_assoc, ← hstep, heq]
    have hsi : (permCoxeterSystem (m + 2)).length (transposition (n := m + 2) i) = 1 := by
      rw [← permCoxeterSystem_simple, CoxeterSystem.length_simple]
    omega
  rw [mul_assoc, ofPerm_mul_sigma_inv_of_isRightDescent hrd]
  nth_rw 1 [← ofPerm_transposition (n := m + 2) i]
  rw [ofPerm_mul_of_length_add hadd, ← mul_assoc, ← hstep]

private lemma exists_conj_ofPerm_eq_append_sq_of_length_topStep_lt {m : ℕ} {π : Perm (Fin (m + 2))}
    (h : (π⁻¹ (Fin.last (m + 1))).val < m + 1)
    (hlt : (permCoxeterSystem (m + 2)).length (topStep π) <
      (permCoxeterSystem (m + 2)).length π) :
    ∃ (α : BraidWord (m + 2)) (i : Fin (m + 1)) (c : BraidGroup (m + 2)),
      α.IsPositive ∧ α.length + 2 = (permCoxeterSystem (m + 2)).length π ∧
        c * ofPerm π * c⁻¹ = (α ++ ([(i, 1), (i, 1)] : BraidWord (m + 2))).toBraid := by
  let i : Fin (m + 1) := ⟨(π⁻¹ (Fin.last (m + 1))).val, h⟩
  have hstep : topStep π = transposition (n := m + 2) i * π * transposition i := topStep_of_lt h
  have hrd := isRightDescent_topStep_index h
  have hlen1 : (permCoxeterSystem (m + 2)).length (π * transposition i) + 1 =
      (permCoxeterSystem (m + 2)).length π := by
    have h1 := (permCoxeterSystem (m + 2)).isRightDescent_iff.mp hrd
    rw [permCoxeterSystem_simple] at h1; omega
  have hld : (permCoxeterSystem (m + 2)).IsLeftDescent (π * transposition i) i := by
    by_contra hnot
    have h2 := (permCoxeterSystem (m + 2)).not_isLeftDescent_iff.mp hnot
    rw [permCoxeterSystem_simple, ← mul_assoc, ← hstep] at h2; omega
  have hlen2 : (permCoxeterSystem (m + 2)).length (topStep π) + 1 =
      (permCoxeterSystem (m + 2)).length (π * transposition i) := by
    have h2 := (permCoxeterSystem (m + 2)).isLeftDescent_iff.mp hld
    rw [permCoxeterSystem_simple, ← mul_assoc, ← hstep] at h2; omega
  have hmul_step : transposition (n := m + 2) i * topStep π = π * transposition i := by
    rw [hstep, ← mul_assoc, ← mul_assoc, transposition_mul_self, one_mul]
  have hadd : (permCoxeterSystem (m + 2)).length (transposition i * topStep π) =
      (permCoxeterSystem (m + 2)).length (transposition i) +
        (permCoxeterSystem (m + 2)).length (topStep π) := by
    have hsi : (permCoxeterSystem (m + 2)).length (transposition (n := m + 2) i) = 1 := by
      rw [← permCoxeterSystem_simple, CoxeterSystem.length_simple]
    rw [hmul_step, hsi]; omega
  have hof : sigma (n := m + 2) i * ofPerm (topStep π) = ofPerm π * (sigma (n := m + 2) i)⁻¹ := by
    nth_rw 1 [← ofPerm_transposition (n := m + 2) i]
    rw [ofPerm_mul_of_length_add hadd, hmul_step, ofPerm_mul_sigma_inv_of_isRightDescent hrd]
  obtain ⟨α, hα_pos, hα_len, hα_braid⟩ := exists_positive_braidWord_ofPerm (topStep π)
  refine ⟨α, i, (sigma (n := m + 2) i)⁻¹, hα_pos, by omega, ?_⟩
  rw [BraidWord.toBraid_append, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
    BraidWord.toBraid_nil, mul_one, Units.val_one, zpow_one, hα_braid]
  have hof' : ofPerm π = sigma (n := m + 2) i * ofPerm (topStep π) * sigma (n := m + 2) i := by
    rw [hof, inv_mul_cancel_right]
  rw [hof']; group

/-- **Cyclic-shift length-drop theorem for full cycles**: for every single `(m + 1)`-cycle
`π : Equiv.Perm (Fin (m + 1))` whose Coxeter length exceeds `m`, Matsumoto's positive lift
`BraidGroup.ofPerm π` is conjugate in `BraidGroup (m + 1)` to
`(α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid` for some positive braid word `α` of length
`(permCoxeterSystem (m + 1)).length π - 2`. -/
theorem BraidGroup.exists_conj_ofPerm_eq_append_sq {m : ℕ} {π : Perm (Fin (m + 1))}
    (hcyc : orbitCount π = 1) (hlen : m < (permCoxeterSystem (m + 1)).length π) :
    ∃ (α : BraidWord (m + 1)) (i : Fin m) (c : BraidGroup (m + 1)),
      α.IsPositive ∧ α.length + 2 = (permCoxeterSystem (m + 1)).length π ∧
        c * ofPerm π * c⁻¹ = (α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid := by
  classical
  cases m with
  | zero =>
    exfalso
    have h1 : π = 1 := Equiv.ext fun x ↦ Fin.ext (by have := x.isLt; have := (π x).isLt; omega)
    rw [h1, CoxeterSystem.length_one] at hlen; omega
  | succ m =>
    have hex := exists_length_iterate_topStep_lt hcyc hlen
    set t₀ := Nat.find hex
    have ht₀_lt : (permCoxeterSystem (m + 2)).length (topStep^[t₀] π) <
        (permCoxeterSystem (m + 2)).length π := Nat.find_spec hex
    have ht₀_pos : 0 < t₀ := by
      rcases Nat.eq_zero_or_pos t₀ with h0 | hpos
      · simp [h0] at ht₀_lt
      · exact hpos
    set t := t₀ - 1
    have ht_succ : t + 1 = t₀ := Nat.sub_add_cancel ht₀_pos
    have hconst : ∀ r ≤ t, (permCoxeterSystem (m + 2)).length (topStep^[r] π) =
        (permCoxeterSystem (m + 2)).length π := fun r hr ↦
      le_antisymm (length_iterate_topStep_le π r) (not_lt.mp (Nat.find_min hex (by omega)))
    have hconj : ∀ r ≤ t, ∃ c : BraidGroup (m + 2),
        c * ofPerm π * c⁻¹ = ofPerm (topStep^[r] π) := by
      intro r
      induction r with
      | zero => intro _; exact ⟨1, by simp⟩
      | succ r ih =>
        intro hr
        obtain ⟨c, hc⟩ := ih (by omega)
        have hlt_r := val_inv_last_lt_of_orbitCount_eq_one
          (by rw [orbitCount_iterate_topStep π r, hcyc])
        have heq_r : (permCoxeterSystem (m + 2)).length (topStep (topStep^[r] π)) =
            (permCoxeterSystem (m + 2)).length (topStep^[r] π) := by
          rw [← Function.iterate_succ_apply' topStep, hconst (r + 1) hr, hconst r (by omega)]
        let s := sigma (n := m + 2) ⟨((topStep^[r] π)⁻¹ (Fin.last (m + 1))).val, hlt_r⟩
        refine ⟨s * c, ?_⟩
        rw [Function.iterate_succ_apply' topStep, ← ofPerm_topStep_of_length_eq hlt_r heq_r, ← hc]
        dsimp only [s]; group
    obtain ⟨c₁, hc₁⟩ := hconj t le_rfl
    have hlt_t := val_inv_last_lt_of_orbitCount_eq_one
      (by rw [orbitCount_iterate_topStep π t, hcyc])
    have hdrop : (permCoxeterSystem (m + 2)).length (topStep (topStep^[t] π)) <
        (permCoxeterSystem (m + 2)).length (topStep^[t] π) := by
      rw [← Function.iterate_succ_apply' topStep, Nat.succ_eq_add_one, ht_succ, hconst t le_rfl]
      exact ht₀_lt
    obtain ⟨α, i, c₂, hα_pos, hα_len, hc₂⟩ :=
      exists_conj_ofPerm_eq_append_sq_of_length_topStep_lt hlt_t hdrop
    rw [hconst t le_rfl] at hα_len
    refine ⟨α, i, c₂ * c₁, hα_pos, hα_len, ?_⟩
    rw [← hc₂, ← hc₁]; group

end PermCyclicShift

/-! ### 4. Rudolph's Square-Ending Theorem for Positive Braid Knots -/

namespace BraidWord

open BraidGroup

section RudolphSquareEnding

private lemma toArtinGroup_ofWord_map_fst {m : ℕ} {w : BraidWord (m + 1)} (hw : w.IsPositive) :
    ArtinMonoid.toArtinGroup (CoxeterMatrix.A (m + 1 - 1))
        (ArtinMonoid.ofWord (CoxeterMatrix.A (m + 1 - 1)) (w.map Prod.fst)) =
      w.toBraid := by
  induction w with
  | nil => rw [List.map_nil, ArtinMonoid.ofWord_nil, map_one, BraidWord.toBraid_nil]
  | cons a w ih =>
    have ha : a.2 = 1 := (isPositive_iff.mp hw) a (List.mem_cons_self ..)
    have hw' : BraidWord.IsPositive (n := m + 1) w := isPositive_iff.mpr fun x hx ↦
      (isPositive_iff.mp hw) x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, ArtinMonoid.ofWord_cons, map_mul, ArtinMonoid.toArtinGroup_gen,
      ih hw', toBraid_cons, ha, Units.val_one, zpow_one, sigma_eq_gen]

private lemma toArtinGroup_simpleLift_eq_ofPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    ArtinMonoid.toArtinGroup (CoxeterMatrix.A (m + 1 - 1))
        (ArtinMonoid.simpleLift (permCoxeterSystem (m + 1)) π) =
      ofPerm π := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem (m + 1)).exists_isReduced π
  rw [ArtinMonoid.simpleLift_wordProd_of_isReduced hω, ArtinMonoid.toArtinGroup_ofWord,
    ofPerm_wordProd hω]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ (sigma_eq_gen i).symm)

private lemma toBraid_map_pos_aux {m : ℕ} (ω : List (Fin (m + 1 - 1))) :
    BraidWord.toBraid (n := m + 1) (ω.map fun j ↦ (j, (1 : ℤˣ))) =
      ArtinMonoid.toArtinGroup (CoxeterMatrix.A (m + 1 - 1))
        (ArtinMonoid.ofWord (CoxeterMatrix.A (m + 1 - 1)) ω) := by
  induction ω with
  | nil => rw [List.map_nil, BraidWord.toBraid_nil, ArtinMonoid.ofWord_nil, map_one]
  | cons j ω ih =>
    rw [List.map_cons, toBraid_cons, Units.val_one, zpow_one, ih, ArtinMonoid.ofWord_cons,
      map_mul, ArtinMonoid.toArtinGroup_gen, sigma_eq_gen]

/-- **Rudolph's square-ending theorem**: every positive braid word `w : BraidWord (m + 1)` closing
to a knot with `m < w.length` is conjugate in `BraidGroup (m + 1)` to
`(α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid` for some positive braid word `α` of length
`w.length - 2` and generator index `i : Fin m`. -/
theorem IsPositive.exists_conj_append_sq {m : ℕ} {w : BraidWord (m + 1)}
    (hw : w.IsPositive) (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) (hlen : m < w.length) :
    ∃ (α : BraidWord (m + 1)) (i : Fin m) (c : BraidGroup (m + 1)),
      α.IsPositive ∧ α.length + 2 = w.length ∧
        c * w.toBraid * c⁻¹ = (α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid := by
  set cs := permCoxeterSystem (m + 1)
  set x : ArtinMonoid (CoxeterMatrix.A (m + 1 - 1)) :=
    ArtinMonoid.ofWord (CoxeterMatrix.A (m + 1 - 1)) (w.map Prod.fst)
  have hx_len : ArtinMonoid.wordLen (CoxeterMatrix.A (m + 1 - 1)) x = w.length := by
    rw [ArtinMonoid.wordLen_ofWord, List.length_map]
  have hx_braid : ArtinMonoid.toArtinGroup (CoxeterMatrix.A (m + 1 - 1)) x = w.toBraid :=
    toArtinGroup_ofWord_map_fst hw
  by_cases hsimple : x ∈ ArtinMonoid.SimpleElements cs
  · let π : Equiv.Perm (Fin (m + 1)) := ArtinMonoid.toCoxeterGroup cs x
    have hπ_eq : π = permHom (m + 1) w.toBraid := by
      rw [← hx_braid, permHom_eq_toCoxeterGroup (m + 1), ArtinMonoid.toCoxeterGroup_toArtinGroup]
    have hcyc : orbitCount π = 1 := by
      have hk' : (⟨m, w.toBraid⟩ : MarkovBraid).componentCount = 1 :=
        (MarkovBraid.isKnot_iff _).mp hk
      rw [MarkovBraid.componentCount_eq_orbitCount] at hk'; rwa [hπ_eq]
    have hπ_len : (permCoxeterSystem (m + 1)).length π = w.length := by
      rw [← hx_len, ← (ArtinMonoid.mem_simpleElements_iff_wordLen_eq cs x).mp hsimple]
    have hof : ofPerm π = w.toBraid := by
      rw [← toArtinGroup_simpleLift_eq_ofPerm π,
        ArtinMonoid.simpleLift_toCoxeterGroup_of_mem hsimple, hx_braid]
    obtain ⟨α, i, c, hα_pos, hα_len, hc⟩ :=
      BraidGroup.exists_conj_ofPerm_eq_append_sq hcyc (by omega)
    exact ⟨α, i, c, hα_pos, by omega, by rwa [hof] at hc⟩
  · set u := ArtinMonoid.maxSimpleLeftDiv cs x
    set q := ArtinMonoid.maxSimpleLeftQuot cs x
    have hu_mem : u ∈ ArtinMonoid.SimpleElements cs :=
      ArtinMonoid.maxSimpleLeftDiv_mem_simpleElements cs x
    have huq : u * q = x := ArtinMonoid.maxSimpleLeftDiv_mul_maxSimpleLeftQuot cs x
    have hq_ne : q ≠ 1 := fun hq1 ↦ by
      rw [hq1, mul_one] at huq; exact hsimple (huq ▸ hu_mem)
    obtain ⟨i, q', hq'⟩ := ArtinMonoid.exists_gen_leftDvd_of_ne_one hq_ne
    have hnot_simple :
        u * ArtinMonoid.gen (CoxeterMatrix.A (m + 1 - 1)) i ∉ ArtinMonoid.SimpleElements cs := by
      intro hmem
      have hdvd : Monoid.LeftDvd (u * ArtinMonoid.gen (CoxeterMatrix.A (m + 1 - 1)) i) x :=
        ⟨q', by rw [mul_assoc, ← hq', huq]⟩
      have hle := ArtinMonoid.wordLen_le_of_leftDvd
        ((ArtinMonoid.leftDvd_maxSimpleLeftDiv_iff hmem).mpr hdvd)
      change ArtinMonoid.wordLen (CoxeterMatrix.A (m + 1 - 1))
          (u * ArtinMonoid.gen (CoxeterMatrix.A (m + 1 - 1)) i) ≤
        ArtinMonoid.wordLen (CoxeterMatrix.A (m + 1 - 1)) u at hle
      rw [ArtinMonoid.wordLen_mul, ArtinMonoid.wordLen_gen] at hle; omega
    have hrdesc : cs.IsRightDescent (ArtinMonoid.toCoxeterGroup cs u) i := by
      by_contra hnot
      have hmem := (ArtinMonoid.simpleLift_mul_gen_mem_simpleElements_iff cs
        (ArtinMonoid.toCoxeterGroup cs u) i).mpr hnot
      rw [ArtinMonoid.simpleLift_toCoxeterGroup_of_mem hu_mem] at hmem
      exact hnot_simple hmem
    obtain ⟨u', hu'⟩ := (ArtinMonoid.gen_rightDvd_iff_isRightDescent hu_mem i).mpr hrdesc
    have hx_fac : x = u' * (ArtinMonoid.gen (CoxeterMatrix.A (m + 1 - 1)) i *
        ArtinMonoid.gen (CoxeterMatrix.A (m + 1 - 1)) i) * q' := by
      rw [← huq, hu', hq']; simp only [mul_assoc]
    obtain ⟨ω₁, hω₁⟩ := ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (m + 1 - 1)) u'
    obtain ⟨ω₂, hω₂⟩ := ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (m + 1 - 1)) q'
    let α : BraidWord (m + 1) := (ω₂ ++ ω₁).map fun j ↦ (j, (1 : ℤˣ))
    refine ⟨α, i, ArtinMonoid.toArtinGroup (CoxeterMatrix.A (m + 1 - 1)) q', ?_, ?_, ?_⟩
    · refine isPositive_iff.mpr fun ⟨a, b⟩ hab ↦ ?_
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hab; exact (Prod.mk.inj hj).2.symm
    · have hwl := congrArg (ArtinMonoid.wordLen (CoxeterMatrix.A (m + 1 - 1))) hx_fac
      rw [hx_len, ArtinMonoid.wordLen_mul, ArtinMonoid.wordLen_mul, ArtinMonoid.wordLen_mul,
        ArtinMonoid.wordLen_gen, ← hω₁, ← hω₂, ArtinMonoid.wordLen_ofWord,
        ArtinMonoid.wordLen_ofWord] at hwl
      have hαlen : α.length = ω₂.length + ω₁.length := by simp [α]
      omega
    · have hbg := congrArg (ArtinMonoid.toArtinGroup (CoxeterMatrix.A (m + 1 - 1))) hx_fac
      rw [hx_braid, map_mul, map_mul, map_mul, ArtinMonoid.toArtinGroup_gen, ← sigma_eq_gen] at hbg
      rw [toBraid_append, toBraid_cons, toBraid_cons, toBraid_nil, mul_one, Units.val_one,
        zpow_one, toBraid_map_pos_aux, ArtinMonoid.ofWord_append, map_mul, hω₁, hω₂, hbg]
      group

/-- Markov-equivalence form of Rudolph's square-ending theorem: every positive braid word
`w : BraidWord (m + 1)` closing to a knot with `m < w.length` is Markov equivalent to a positive
braid word of the same length ending in `[(i, 1), (i, 1)]`. -/
theorem IsPositive.exists_markovEquiv_append_sq {m : ℕ} {w : BraidWord (m + 1)}
    (hw : w.IsPositive) (hk : (⟨m, w.toBraid⟩ : MarkovBraid).IsKnot) (hlen : m < w.length) :
    ∃ (α : BraidWord (m + 1)) (i : Fin m),
      α.IsPositive ∧ α.length + 2 = w.length ∧
        MarkovEquiv ⟨m, w.toBraid⟩
          ⟨m, (α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid⟩ := by
  obtain ⟨α, i, c, hα_pos, hα_len, hc⟩ := hw.exists_conj_append_sq hk hlen
  have hm := (IsMarkovMove.conj w.toBraid c).markovEquiv
  rw [hc] at hm
  exact ⟨α, i, hα_pos, hα_len, hm.symm⟩

end RudolphSquareEnding

end BraidWord

end TauCeti
