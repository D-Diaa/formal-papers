module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs

import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.AlgebraicReduction
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.BlockCounting
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.MultiDimReparam

/-!
# O-Minimal $C^r$ Reparameterization, Regular Nash Blocks, and Pila–Wilkie Counting

Unconditional proofs, from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of
the core counting theorems in o-minimal geometry for an arbitrary geometric o-minimal structure
`D : Real.OMinimalStructure` on $\mathbb{R}$:

1. **Yomdin–Gromov $C^r$ Reparameterization**: every `D`-definable family (respectively set) of
   fiber dimension at most $m$ inside $(0, 1)^n$ admits a uniform definable $C^r$
   $m$-reparameterization with derivative bound $1$.
2. **Pila–Wilkie (2006) Regular Nash Block Family Theorem**: rational points of height at most $T$
   on every fiber of a definable family are covered by at most $C T^\varepsilon$ regular Nash
   blocks drawn from finitely many definable block families.
3. **Pila (2009) Bounded-Degree Counting Theorem & Pila–Wilkie (2006) Corollaries**:
   subpolynomial bounds $|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$ for algebraic points of
   coordinate degree at most $k$ and absolute multiplicative Weil height at most $T$, together with
   the uniform family rational point counting bound.

## Main results

- `PaperLib.Real.OMinimalStructure.exists_reparam_of_subset_posUnitCube`: single-set $C^r$
  Yomdin–Gromov reparameterization for a `D`-definable subset $X \subseteq (0, 1)^n$ of dimension
  at most $m$.
- `PaperLib.Real.OMinimalStructure.IsRegularBlock.subsingleton_zero`: every $0$-dimensional regular
  Nash block is a subsingleton.
- `PaperLib.Real.OMinimalStructure.exists_blockFamily_cover_rationalPoints`,
  `PaperLib.Real.OMinimalStructure.exists_block_cover_rationalPoints`: unconditional Pila–Wilkie
  regular Nash block covering theorems for definable families and sets.
- `PaperLib.Real.OMinimalStructure.card_boundedDegreePoints_transcendentalPart_le`,
  `PaperLib.Real.OMinimalStructure.card_boundedDegreePoints_transcendentalPart_le_nat`:
  unconditional Pila (2009) bounded-degree counting theorem for $k \ge 1$ and all $k \in
  \mathbb{N}$.
- `PaperLib.Real.OMinimalStructure.card_rationalPoints_transcendentalPart_le`,
  `PaperLib.Real.OMinimalStructure.card_boundedDegreePoints_le_of_algebraicPart_eq_empty`,
  `PaperLib.Real.OMinimalStructure.card_rationalPoints_le_of_algebraicPart_eq_empty`,
  `PaperLib.Real.OMinimalStructure.card_rationalPoints_transcendentalPart_fiber_le`:
  unconditional Pila–Wilkie (2006) rational and uniform family counting theorems.

## References

- E. Bombieri and J. Pila, *The number of integral points on arcs and ovals*, Duke Math. J. 59
  (1989), no. 2, 337–357.
- M. Gromov, *Entropy, homology and semialgebraic geometry*, Astérisque 145–146 (1987), 225–240.
- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
- J. Pila, *On the algebraic points of a definable set*, Selecta Math. (N.S.) 15 (2009), no. 1,
  151–170.
- Y. Yomdin, *Volume growth and entropy*, Israel J. Math. 57 (1987), no. 3, 285–300.
-/

public section

open Real Set
open Real.OMinimalStructure (CellType)

namespace PaperLib.Real

namespace OMinimalStructure

/-! ### Single-Set $C^r$ Yomdin–Gromov Reparameterization -/

/-- **Single-set $C^r$ Yomdin–Gromov Reparameterization Theorem.**
For any geometric o-minimal structure `D` on `ℝ`, any `r m n : ℕ`, and any `D`-definable subset
$X \subseteq (0, 1)^n$ containing no $C^0$ `D`-cell of dimension greater than $m$, there exist
finitely many `D`-definable $C^r$-bounded parameterizations $\phi_j : (0, 1)^m \to X$ with
derivative bound $1$ whose images cover $X$. -/
theorem exists_reparam_of_subset_posUnitCube (D : OMinimalStructure) (r m n : ℕ)
    {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (hdim : ∀ (τ : CellType n) (C : Set (Fin n → ℝ)),
      D.IsSmoothCell 0 τ C → C ⊆ X → τ.dim ≤ m)
    (hcube : X ⊆ posUnitCube n) :
    ∃ (K : ℕ) (Φ : Fin K → (Fin m → ℝ) → (Fin n → ℝ)),
      (∀ j : Fin K, D.IsDefinableMap (posUnitCube m) (Φ j)) ∧
      (∀ j : Fin K, IsSmoothBoundedParam r 1 (Φ j) ∧ Set.MapsTo (Φ j) (posUnitCube m) X) ∧
      X ⊆ ⋃ j : Fin K, Φ j '' posUnitCube m := by
  classical
  let X0 : Set (Fin (0 + n) → ℝ) := {z | z ∘ Fin.natAdd 0 ∈ X}
  have hX0_def : D.IsDefinable X0 := hX.preimage_coord (Fin.natAdd 0)
  have hX0_fib : ∀ w : Fin 0 → ℝ, {y : Fin n → ℝ | Fin.append w y ∈ X0} = X := fun w ↦ by
    ext y
    change Fin.append w y ∘ Fin.natAdd 0 ∈ X ↔ y ∈ X
    have hcomp : Fin.append w y ∘ Fin.natAdd 0 = y := funext fun i ↦ Fin.append_right w y i
    rw [hcomp]
  have hX0_dim : HasFiberDimLe D m X0 := hasFiberDimLe_iff.mpr fun w τ C hC hCX ↦
    hdim τ C hC (hX0_fib w ▸ hCX)
  have hX0_cube : ∀ (w : Fin 0 → ℝ) (y : Fin n → ℝ), Fin.append w y ∈ X0 → y ∈ posUnitCube n := by
    intro w y hy
    exact hcube (by rwa [← hX0_fib w])
  obtain ⟨K, P, Ψ, _, hΨ_def, hΨ_bd, hΨ_cov⟩ :=
    hasUniformReparameterization_iff.mp (exists_uniform_reparam D r m 0 n hX0_def hX0_dim hX0_cube)
  let active : Finset (Fin K) := Finset.univ.filter fun j ↦ Fin.elim0 ∈ P j
  let e := active.equivFin
  refine ⟨active.card, fun a t ↦ Ψ (e.symm a).1 (Fin.append Fin.elim0 t), ?_, ?_, ?_⟩
  · intro a
    let j : Fin K := (e.symm a).1
    have hj : Fin.elim0 ∈ P j := (Finset.mem_filter.mp (e.symm a).2).2
    let dom : Set (Fin (0 + m) → ℝ) :=
      {z | (fun b : Fin 0 ↦ z (Fin.castAdd m b)) ∈ P j ∧
        (fun b : Fin m ↦ z (Fin.natAdd 0 b)) ∈ posUnitCube m}
    have hdom_eq : dom = {z : Fin (0 + m) → ℝ | z ∘ Fin.natAdd 0 ∈ posUnitCube m} := by
      ext z
      refine ⟨fun hz ↦ hz.2, fun hz ↦ ⟨?_, hz⟩⟩
      convert hj
    have hΨj : D.IsDefinableMap dom (Ψ j) := hΨ_def j
    have hcomp : ∀ i : Fin n,
        D.IsDefinableFun (posUnitCube m) (fun t ↦ Ψ j (Fin.append Fin.elim0 t) i) := fun i ↦ by
      have hgr_eq :
          {p : Fin (m + 1) → ℝ | Fin.init p ∈ posUnitCube m ∧
            p (Fin.last m) = Ψ j (Fin.append Fin.elim0 (Fin.init p)) i} =
          (fun p : Fin (m + 1) → ℝ ↦
              p ∘ (finCongr (by omega : (0 + m) + 1 = m + 1))) ⁻¹'
            {p : Fin ((0 + m) + 1) → ℝ |
              Fin.init p ∈ dom ∧ p (Fin.last (0 + m)) = Ψ j (Fin.init p) i} := by
        ext p
        simp only [mem_preimage, mem_ofPred_eq, hdom_eq]
        have hinit : Fin.init (p ∘ finCongr (by omega : (0 + m) + 1 = m + 1)) =
            Fin.append Fin.elim0 (Fin.init p) := by
          ext b
          have hb : b = Fin.natAdd 0 (Fin.cast (zero_add m) b) := Fin.ext (by simp)
          rw [hb, Fin.append_right]
          exact congrArg p (Fin.ext (by simp [Fin.castSucc]))
        have hlast : (p ∘ finCongr (by omega : (0 + m) + 1 = m + 1)) (Fin.last (0 + m)) =
            p (Fin.last m) := by
          simp [Fin.last]
        have happ : Fin.append Fin.elim0 (Fin.init p) ∘ Fin.natAdd 0 = Fin.init p :=
          funext fun k ↦ Fin.append_right Fin.elim0 (Fin.init p) k
        rw [hinit, hlast, happ]
      change D.IsDefinable {p : Fin (m + 1) → ℝ | Fin.init p ∈ posUnitCube m ∧
        p (Fin.last m) = Ψ j (Fin.append Fin.elim0 (Fin.init p)) i}
      rw [hgr_eq]
      exact (hΨj.2 i).preimage_coord (finCongr (by omega : (0 + m) + 1 = m + 1))
    exact ⟨isDefinable_posUnitCube D m, hcomp⟩
  · intro a
    have hj : Fin.elim0 ∈ P (e.symm a).1 := (Finset.mem_filter.mp (e.symm a).2).2
    have hbd := hΨ_bd (e.symm a).1 Fin.elim0 hj
    exact ⟨hbd.1, hX0_fib Fin.elim0 ▸ hbd.2⟩
  · intro y hy
    have hy0 : y ∈ {y : Fin n → ℝ | Fin.append Fin.elim0 y ∈ X0} := by rwa [hX0_fib Fin.elim0]
    obtain ⟨j, hjP, t, ht, rfl⟩ := by
      simpa only [mem_iUnion, mem_image, exists_prop] using hΨ_cov Fin.elim0 hy0
    have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjP⟩
    refine mem_iUnion.mpr ⟨e ⟨j, hj_act⟩, t, ht, ?_⟩
    simp

/-! ### Zero-Dimensional Regular Nash Blocks -/

/-- Every `0`-dimensional regular Nash block in `D` is a subsingleton (in fact a singleton). -/
theorem IsRegularBlock.subsingleton_zero {D : OMinimalStructure} {n : ℕ} {B : Set (Fin n → ℝ)}
    (hB : IsRegularBlock D 0 B) : B.Subsingleton := by
  obtain ⟨_, _, _, U, ψ, _, _, _, _, _, rfl⟩ := isRegularBlock_iff.mp hB
  rintro _ ⟨u₁, _, rfl⟩ _ ⟨u₂, _, rfl⟩
  rw [Subsingleton.elim u₁ u₂]

/-! ### Unconditional Pila–Wilkie Block Family and Block Covering Theorems -/

/-- **Pila–Wilkie (2006) Regular Nash Block Family Theorem.**
For any geometric o-minimal structure `D` on `ℝ`, any `D`-definable family
$Z \subseteq \mathbb{R}^{p + n}$ of fiber dimension at most $m$, and any $\varepsilon > 0$, there
exist a constant $C > 0$ and finitely many `D`-definable block families $W_0, \dots, W_{J-1}$ of
dimensions $b_j \le m$ whose fibers lie inside $Z_w$ such that for every $w \in \mathbb{R}^p$ and
every $T \ge 1$, the rational points $Z_w(\mathbb{Q}, T)$ of multiplicative Weil height at most $T$
are covered by at most $C T^\varepsilon$ blocks from the families $W_j$. -/
theorem exists_blockFamily_cover_rationalPoints (D : OMinimalStructure)
    {p n m : ℕ} {Z : Set (Fin (p + n) → ℝ)} (hZ : D.IsDefinable Z) (hdim : HasFiberDimLe D m Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (J : ℕ) (b : Fin J → ℕ) (q : Fin J → ℕ)
      (W : ∀ idx : Fin J, Set (Fin ((p + q idx) + n) → ℝ)),
      0 < C ∧ (∀ idx : Fin J, b idx ≤ m) ∧
      (∀ idx : Fin J, IsDefinableBlockFamily D (b idx) (W idx)) ∧
      (∀ (idx : Fin J) (w : Fin p → ℝ) (u : Fin (q idx) → ℝ) (y : Fin n → ℝ),
        Fin.append (Fin.append w u) y ∈ W idx → Fin.append w y ∈ Z) ∧
      ∀ (w : Fin p → ℝ) (T : ℝ), 1 ≤ T →
        ∃ 𝒮 : Finset (Σ idx : Fin J, Fin (q idx) → ℝ), (𝒮.card : ℝ) ≤ C * T ^ ε ∧
          Real.rationalPoints {y : Fin n → ℝ | Fin.append w y ∈ Z} T ⊆
            ⋃ s ∈ 𝒮, {y : Fin n → ℝ | Fin.append (Fin.append w s.2) y ∈ W s.1} :=
  exists_blockFamily_cover_rationalPoints_of_reparam D
    (fun r m p n _ hX hdimX hcube ↦ exists_uniform_reparam D r m p n hX hdimX hcube)
    hZ hdim hε

/-- **Regular Nash Block Covering Theorem for a Single Definable Set.**
For any geometric o-minimal structure `D` on `ℝ`, any `D`-definable set $Z \subseteq \mathbb{R}^n$,
and any $\varepsilon > 0$, there exists $C > 0$ such that for every $T \ge 1$, the rational points
$Z(\mathbb{Q}, T)$ are covered by at most $C T^\varepsilon$ regular Nash blocks contained in $Z$.
-/
theorem exists_block_cover_rationalPoints (D : OMinimalStructure)
    {n : ℕ} {Z : Set (Fin n → ℝ)} (hZ : D.IsDefinable Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ ℬ : Finset (Set (Fin n → ℝ)), (ℬ.card : ℝ) ≤ C * T ^ ε ∧
        (∀ B ∈ ℬ, B ⊆ Z ∧ ∃ b : ℕ, IsRegularBlock D b B) ∧
        Real.rationalPoints Z T ⊆ ⋃ B ∈ ℬ, B :=
  exists_block_cover_rationalPoints_of_reparam D
    (fun r m p n _ hX hdimX hcube ↦ exists_uniform_reparam D r m p n hX hdimX hcube)
    n Z hZ hε

/-! ### Unconditional Pila (2009) Bounded-Degree & Pila–Wilkie (2006) Counting Theorems -/

/-- **Pila's (2009) Bounded-Degree Counting Theorem.**
For any geometric o-minimal structure `D` on `ℝ`, any `D`-definable subset
$X \subseteq \mathbb{R}^n$, any degree bound $k \ge 1$, and any $\varepsilon > 0$, there exists a
constant $C > 0$ such that for all $T \ge 1$, the number of points of coordinate degree at most $k$
and absolute multiplicative Weil height at most $T$ in $X^{\mathrm{trans}} = X \setminus
X^{\mathrm{alg}}$ satisfies $|X^{\mathrm{trans}}(k, T)| \le C T^\varepsilon$. -/
theorem card_boundedDegreePoints_transcendentalPart_le
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((Real.boundedDegreePoints (Real.transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε :=
  pila_boundedDegree_of_blockCover D
    (fun _ _ hZ _ hε' ↦ exists_block_cover_rationalPoints D hZ hε')
    hX hk hε

/-- Extension of Pila's bounded-degree counting theorem to all natural degree bounds $k \in
\mathbb{N}$ (including $k = 0$), via degree monotonicity and Northcott finiteness. -/
theorem card_boundedDegreePoints_transcendentalPart_le_nat
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((Real.boundedDegreePoints (Real.transcendentalPart X) k T).ncard : ℝ) ≤ C * T ^ ε := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    card_boundedDegreePoints_transcendentalPart_le D hX (le_max_right k 1) hε
  refine ⟨C, hC_pos, fun T hT ↦ (Nat.cast_le.mpr ?_).trans (hbound T hT)⟩
  exact Set.ncard_le_ncard
    (boundedDegreePoints_mono_degree (transcendentalPart X) (le_max_left k 1) T)
    (finite_boundedDegreePoints (transcendentalPart X) (max k 1) T)

/-- **Pila–Wilkie (2006) Rational Point Counting Theorem.**
For any geometric o-minimal structure `D` on `ℝ`, any `D`-definable subset
$X \subseteq \mathbb{R}^n$, and any $\varepsilon > 0$, there exists $C > 0$ such that
$|X^{\mathrm{trans}}(\mathbb{Q}, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem card_rationalPoints_transcendentalPart_le
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((Real.rationalPoints (Real.transcendentalPart X) T).ncard : ℝ) ≤ C * T ^ ε := by
  simpa only [boundedDegreePoints_one_eq_rationalPoints] using
    card_boundedDegreePoints_transcendentalPart_le D hX le_rfl hε

/-- When a `D`-definable subset $X \subseteq \mathbb{R}^n$ has empty algebraic part
(`Real.algebraicPart X = ∅`), for every $k \ge 1$ and $\varepsilon > 0$ there exists $C > 0$ such
that $|X(k, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem card_boundedDegreePoints_le_of_algebraicPart_eq_empty
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (halg : Real.algebraicPart X = ∅) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((Real.boundedDegreePoints X k T).ncard : ℝ) ≤ C * T ^ ε := by
  simpa only [transcendentalPart_eq_self_iff.mpr halg] using
    card_boundedDegreePoints_transcendentalPart_le D hX hk hε

/-- When a `D`-definable subset $X \subseteq \mathbb{R}^n$ has empty algebraic part
(`Real.algebraicPart X = ∅`), for every $\varepsilon > 0$ there exists $C > 0$ such that
$|X(\mathbb{Q}, T)| \le C T^\varepsilon$ for all $T \ge 1$. -/
theorem card_rationalPoints_le_of_algebraicPart_eq_empty
    (D : OMinimalStructure) {n : ℕ} {X : Set (Fin n → ℝ)} (hX : D.IsDefinable X)
    (halg : Real.algebraicPart X = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ((Real.rationalPoints X T).ncard : ℝ) ≤ C * T ^ ε := by
  simpa only [transcendentalPart_eq_self_iff.mpr halg] using
    card_rationalPoints_transcendentalPart_le D hX hε

/-- **Uniform Family Pila–Wilkie (2006) Rational Point Counting Theorem.**
For any geometric o-minimal structure `D` on `ℝ`, any `D`-definable family
$Z \subseteq \mathbb{R}^{p + n}$, and any $\varepsilon > 0$, there exists a uniform constant
$C > 0$ such that for every parameter $w \in \mathbb{R}^p$ and every $T \ge 1$, the transcendental
part of the fiber $Z_w = \{y \in \mathbb{R}^n \mid (w, y) \in Z\}$ contains at most
$C T^\varepsilon$ rational points of height at most $T$. -/
theorem card_rationalPoints_transcendentalPart_fiber_le
    (D : OMinimalStructure) {p n : ℕ} {Z : Set (Fin (p + n) → ℝ)} (hZ : D.IsDefinable Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Fin p → ℝ) (T : ℝ), 1 ≤ T →
      ((Real.rationalPoints
        (Real.transcendentalPart {y : Fin n → ℝ | Fin.append w y ∈ Z}) T).ncard : ℝ) ≤
        C * T ^ ε := by
  classical
  obtain ⟨C, J, b, q, W, hC, _, hW, hsub, hcov⟩ :=
    exists_blockFamily_cover_rationalPoints D hZ (hasFiberDimLe_ambient D Z) hε
  refine ⟨C, hC, fun w T hT ↦ ?_⟩
  let Zw : Set (Fin n → ℝ) := {y : Fin n → ℝ | Fin.append w y ∈ Z}
  obtain ⟨𝒮, hS_card, hS_cov⟩ := hcov w T hT
  let piece : (Σ idx : Fin J, Fin (q idx) → ℝ) → Set (Fin n → ℝ) := fun s ↦
    {y : Fin n → ℝ | Fin.append (Fin.append w s.2) y ∈ W s.1} ∩ Real.transcendentalPart Zw
  have hpiece_sub : ∀ s : Σ idx : Fin J, Fin (q idx) → ℝ, (piece s).Subsingleton := by
    intro s
    let B : Set (Fin n → ℝ) := {y : Fin n → ℝ | Fin.append (Fin.append w s.2) y ∈ W s.1}
    by_cases hne : B.Nonempty
    · have hB_reg : IsRegularBlock D (b s.1) B :=
        (isDefinableBlockFamily_iff.mp (hW s.1)).2 w s.2 hne
      have hB_sub : B ⊆ Zw := fun y hy ↦ hsub s.1 w s.2 y hy
      rcases Nat.eq_zero_or_pos (b s.1) with hb0 | hbpos
      · rw [hb0] at hB_reg
        exact hB_reg.subsingleton_zero.anti inter_subset_left
      · have hB_alg : B ⊆ Real.algebraicPart Zw := hB_reg.subset_algebraicPart hbpos hB_sub
        have hempty : piece s = ∅ := by
          ext y
          simp only [piece, mem_inter_iff, mem_transcendentalPart_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hyB hyZw hy_nalg
          exact hy_nalg (hB_alg hyB)
        rw [hempty]
        exact Set.subsingleton_empty
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hempty : piece s = ∅ := by
        change B ∩ Real.transcendentalPart Zw = ∅
        rw [hne, empty_inter]
      rw [hempty]
      exact Set.subsingleton_empty
  have hcover : Real.rationalPoints (Real.transcendentalPart Zw) T ⊆ ⋃ s ∈ 𝒮, piece s := by
    intro y hy
    have hy_tr : y ∈ Real.transcendentalPart Zw := (Real.mem_rationalPoints_iff.mp hy).1
    have hy_rat : y ∈ Real.rationalPoints Zw T :=
      Real.mem_rationalPoints_iff.mpr
        ⟨(Real.mem_transcendentalPart_iff.mp hy_tr).1, (Real.mem_rationalPoints_iff.mp hy).2⟩
    obtain ⟨s, hs, hyB⟩ := Set.mem_iUnion₂.mp (hS_cov hy_rat)
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hyB, hy_tr⟩
  have hfin : ∀ s ∈ 𝒮, (piece s).Finite := fun s _ ↦ (hpiece_sub s).finite
  have hcard_piece : ∀ s ∈ 𝒮, (piece s).ncard ≤ 1 := fun s _ ↦ by
    rcases (hpiece_sub s).eq_empty_or_singleton with h | ⟨x, h⟩ <;> simp [h]
  have hncard_biUnion : (⋃ s ∈ 𝒮, piece s).ncard ≤ ∑ s ∈ 𝒮, (piece s).ncard := by
    refine Finset.induction_on 𝒮 (by simp) ?_
    intro a s ha ih
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (piece a) (⋃ x ∈ s, piece x)).trans (Nat.add_le_add_left ih _)
  have hncard : (Real.rationalPoints (Real.transcendentalPart Zw) T).ncard ≤ 𝒮.card :=
    (Set.ncard_le_ncard hcover (𝒮.finite_toSet.biUnion hfin)).trans
      (hncard_biUnion.trans ((Finset.sum_le_sum hcard_piece).trans (by simp)))
  exact (Nat.cast_le.mpr hncard).trans hS_card

end OMinimalStructure

end PaperLib.Real
