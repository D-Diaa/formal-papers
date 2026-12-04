module

public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.InformationTheory.Coding.CoveringRate

import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Fractional Strong Powers and Fractional Graph Capacity

This module develops Hamming-constrained strong graph powers $G(r, k)$, the $\gamma$-fractional
zero-error capacities $\Theta_\gamma(G)$ (under both floor and ceiling rounding conventions), and
the degree-based fractional lower-bound density function $f(\gamma, x)$:

1. **Hamming-constrained strong graph powers (`SimpleGraph.fracStrongPow`)**: On vertex set
   `Fin r → V`, two tuples are adjacent iff they are adjacent in `G.strongPow r` and differ in at
   most `k` coordinates (`hammingDist u v ≤ k`), with decidable adjacency, monotonicity in both
   `G` and `k`, agreement with `G.strongPow r` for `r ≤ k`, isomorphism congruence
   `SimpleGraph.fracStrongPowCongr`, and vanishing on `⊥`.
2. **Fractional graph capacities (`SimpleGraph.fracCapacity`, `SimpleGraph.fracCapacityCeil`)**:
   The suprema $\sup_{r \ge 1/\gamma} \alpha(G(r, \lfloor \gamma r \rfloor))^{1/r}$ and
   $\sup_{r \ge 1/\gamma} \alpha(G(r, \lceil \gamma r \rceil))^{1/r}$, establishing boundedness
   above, nonnegativity, vertex-cardinality upper bounds, comparison between ceiling and floor
   conventions, reduction to `SimpleGraph.shannonCapacity` at $\gamma = 1$, graph-isomorphism
   invariance, and subgraph antitonicity.
3. **Fractional lower-bound density function (`SimpleGraph.fracLowerBoundFn`)**: The piecewise
   entropy-power density function $f(\gamma, x)$, positivity, antitonicity on $(0, \infty)$,
   evaluation at $\gamma = 1$, and simplification for $0 < \gamma \le 1/2$ and $x \ge 1$.

All results are proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.fracStrongPow`, `SimpleGraph.fracStrongPow_adj`, `SimpleGraph.fracStrongPow_def`,
  `SimpleGraph.instDecidableRelFracStrongPowAdj`, `SimpleGraph.fracStrongPow_mono`,
  `SimpleGraph.fracStrongPow_le_strongPow`, `SimpleGraph.fracStrongPow_eq_strongPow_of_le`,
  `SimpleGraph.fracStrongPow_self_eq_strongPow`, `SimpleGraph.fracStrongPowCongr`,
  `SimpleGraph.fracStrongPowCongr_toEquiv`, `SimpleGraph.fracStrongPowCongr_apply`,
  `SimpleGraph.fracStrongPowCongr_symm_apply`, `SimpleGraph.fracStrongPow_bot`.
* `SimpleGraph.fracCapacity`, `SimpleGraph.fracCapacity_def`, `SimpleGraph.fracCapacityCeil`,
  `SimpleGraph.fracCapacityCeil_def`, `SimpleGraph.bddAbove_fracCapacity_set`,
  `SimpleGraph.bddAbove_fracCapacityCeil_set`, `SimpleGraph.fracCapacity_nonneg`,
  `SimpleGraph.fracCapacityCeil_nonneg`, `SimpleGraph.fracCapacity_le_card`,
  `SimpleGraph.fracCapacityCeil_le_card`, `SimpleGraph.fracCapacityCeil_le_fracCapacity`,
  `SimpleGraph.fracCapacity_one_eq_shannonCapacity`,
  `SimpleGraph.fracCapacityCeil_one_eq_shannonCapacity`, `SimpleGraph.fracCapacity_eq_of_iso`,
  `SimpleGraph.fracCapacityCeil_eq_of_iso`, `SimpleGraph.fracCapacity_anti`,
  `SimpleGraph.fracCapacityCeil_anti`, `SimpleGraph.indepNum_rpow_le_fracCapacity`,
  `SimpleGraph.indepNum_rpow_le_fracCapacityCeil`.
* `SimpleGraph.fracLowerBoundFn`, `SimpleGraph.fracLowerBoundFn_def`,
  `SimpleGraph.fracLowerBoundFn_pos`, `SimpleGraph.fracLowerBoundFn_antitoneOn`,
  `SimpleGraph.fracLowerBoundFn_one`, `SimpleGraph.fracLowerBoundFn_eq_of_le_half`.
-/

public section

namespace SimpleGraph

open Filter Set
open scoped Topology

/-! ### 1. Hamming-Constrained Strong Graph Powers -/

section FracStrongPow

variable {V W : Type*}

/-- The Hamming-constrained strong graph power $G(r, k)$ on vertex set `Fin r → V`:
two tuples `u, v` are adjacent if and only if they are adjacent in `G.strongPow r` and differ
in at most `k` coordinates (`hammingDist u v ≤ k`). -/
noncomputable def fracStrongPow (G : SimpleGraph V) (r k : ℕ) : SimpleGraph (Fin r → V) where
  Adj u v := (G.strongPow r).Adj u v ∧
    @hammingDist (Fin r) (fun _ ↦ V) _ (fun _ ↦ Classical.decEq V) u v ≤ k
  symm := ⟨fun u v ⟨hadj, hdist⟩ ↦
    ⟨(G.strongPow r).adj_symm hadj, by
      simpa [@hammingDist_comm (Fin r) (fun _ ↦ V) _ (fun _ ↦ Classical.decEq V)] using hdist⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ (G.strongPow r).loopless.irrefl u hadj⟩

private lemma hammingDist_eq_classical [DecidableEq V] {r : ℕ} (u v : Fin r → V) :
    @hammingDist (Fin r) (fun _ ↦ V) _ (fun _ ↦ Classical.decEq V) u v = hammingDist u v := by
  simp only [hammingDist]

/-- Adjacency characterization for `SimpleGraph.fracStrongPow`. -/
@[simp, grind =]
theorem fracStrongPow_adj [DecidableEq V] {G : SimpleGraph V} {r k : ℕ} {u v : Fin r → V} :
    (G.fracStrongPow r k).Adj u v ↔ (G.strongPow r).Adj u v ∧ hammingDist u v ≤ k := by
  change ((G.strongPow r).Adj u v ∧
    @hammingDist (Fin r) (fun _ ↦ V) _ (fun _ ↦ Classical.decEq V) u v ≤ k) ↔ _
  rw [hammingDist_eq_classical]

/-- Definitional unfolding of `SimpleGraph.fracStrongPow`. -/
theorem fracStrongPow_def [DecidableEq V] (G : SimpleGraph V) (r k : ℕ) (u v : Fin r → V) :
    (G.fracStrongPow r k).Adj u v = ((G.strongPow r).Adj u v ∧ hammingDist u v ≤ k) :=
  propext fracStrongPow_adj

/-- Adjacency in `G.fracStrongPow r k` is decidable when equality and adjacency in `G` are
decidable. -/
scoped instance instDecidableRelFracStrongPowAdj [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r k : ℕ) : DecidableRel (G.fracStrongPow r k).Adj := fun u v ↦
  decidable_of_iff ((G.strongPow r).Adj u v ∧ hammingDist u v ≤ k) fracStrongPow_adj.symm

/-- Monotonicity of `SimpleGraph.fracStrongPow` in both the base graph and the Hamming
bound. -/
@[gcongr]
theorem fracStrongPow_mono {G H : SimpleGraph V} (h : G ≤ H) (r : ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : G.fracStrongPow r k₁ ≤ H.fracStrongPow r k₂ := by
  classical
  intro u v hadj
  rw [fracStrongPow_adj] at hadj ⊢
  exact ⟨strongPow_mono h r hadj.1, hadj.2.trans hk⟩

/-- `G.fracStrongPow r k` is a spanning subgraph of `G.strongPow r`. -/
theorem fracStrongPow_le_strongPow (G : SimpleGraph V) (r k : ℕ) :
    G.fracStrongPow r k ≤ G.strongPow r := by
  classical
  intro u v hadj
  exact (fracStrongPow_adj.mp hadj).1

/-- Whenever `r ≤ k`, the Hamming distance bound is vacuous and `G.fracStrongPow r k` equals
`G.strongPow r`. -/
theorem fracStrongPow_eq_strongPow_of_le (G : SimpleGraph V) {r k : ℕ} (hrk : r ≤ k) :
    G.fracStrongPow r k = G.strongPow r := by
  classical
  ext u v
  rw [fracStrongPow_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hammingDist_le_card_fintype (x := u) (y := v)).trans
    (by simpa [Fintype.card_fin] using hrk)⟩⟩

/-- At `k = d`, `G.fracStrongPow d d` equals the full strong power `G.strongPow d`. -/
@[simp]
theorem fracStrongPow_self_eq_strongPow (G : SimpleGraph V) (d : ℕ) :
    G.fracStrongPow d d = G.strongPow d :=
  fracStrongPow_eq_strongPow_of_le G le_rfl

/-- Congruence graph isomorphism `(G ≃g H) → G.fracStrongPow r k ≃g H.fracStrongPow r k`. -/
def fracStrongPowCongr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r k : ℕ) :
    G.fracStrongPow r k ≃g H.fracStrongPow r k where
  toEquiv := Equiv.piCongrRight fun _ ↦ e.toEquiv
  map_rel_iff' {u v} := by
    classical
    change (H.fracStrongPow r k).Adj (fun i ↦ e (u i)) (fun i ↦ e (v i)) ↔
      (G.fracStrongPow r k).Adj u v
    have hdist : hammingDist (fun i ↦ e (u i)) (fun i ↦ e (v i)) = hammingDist u v := by
      simp only [hammingDist]; congr 1; ext i; simp [e.injective.ne_iff]
    rw [fracStrongPow_adj, fracStrongPow_adj, hdist]
    exact and_congr_left' (Iso.strongPowCongr e r).map_rel_iff

/-- The underlying equivalence of `SimpleGraph.fracStrongPowCongr`. -/
@[simp]
theorem fracStrongPowCongr_toEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r k : ℕ) :
    (fracStrongPowCongr e r k).toEquiv = Equiv.piCongrRight fun _ ↦ e.toEquiv := by
  rfl

/-- Pointwise action of `SimpleGraph.fracStrongPowCongr`. -/
@[simp]
theorem fracStrongPowCongr_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r k : ℕ) (u : Fin r → V) (i : Fin r) :
    fracStrongPowCongr e r k u i = e (u i) := by
  rfl

/-- Pointwise action of the inverse of `SimpleGraph.fracStrongPowCongr`. -/
@[simp]
theorem fracStrongPowCongr_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r k : ℕ) (v : Fin r → W) (i : Fin r) :
    (fracStrongPowCongr e r k).symm v i = e.symm (v i) := by
  rfl

/-- The fractional strong power of an edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem fracStrongPow_bot (V : Type*) (r k : ℕ) :
    (⊥ : SimpleGraph V).fracStrongPow r k = ⊥ := by
  classical
  ext u v
  simp only [fracStrongPow_adj, strongPow_adj, bot_adj, or_false, iff_false, not_and, not_le]
  intro ⟨hne, hcoord⟩
  exact absurd (funext hcoord) hne

end FracStrongPow

/-! ### 2. Fractional Graph Capacity (Floor and Ceiling Conventions) -/

section FracCapacity

variable {V W : Type*}

/-- The $\gamma$-fractional graph capacity $\Theta_\gamma(G)$ (floor rounding convention):
$\sup_{r \ge 1 / \gamma} \alpha(G(r, \lfloor \gamma r \rfloor))^{1/r}$. Evaluates to `0` when
`γ ≤ 0`. -/
noncomputable def fracCapacity (G : SimpleGraph V) (γ : ℝ) : ℝ :=
  sSup ((fun r : ℕ ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
    {r : ℕ | 1 ≤ γ * r})

/-- Definitional unfolding of `SimpleGraph.fracCapacity`. -/
theorem fracCapacity_def (G : SimpleGraph V) (γ : ℝ) :
    G.fracCapacity γ =
      sSup ((fun r : ℕ ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
        {r : ℕ | 1 ≤ γ * r}) := by rfl

/-- The $\gamma$-fractional graph capacity under ceiling rounding:
$\sup_{r \ge 1 / \gamma} \alpha(G(r, \lceil \gamma r \rceil))^{1/r}$. Evaluates to `0` when
`γ ≤ 0`. -/
noncomputable def fracCapacityCeil (G : SimpleGraph V) (γ : ℝ) : ℝ :=
  sSup ((fun r : ℕ ↦ ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
    {r : ℕ | 1 ≤ γ * r})

/-- Definitional unfolding of `SimpleGraph.fracCapacityCeil`. -/
theorem fracCapacityCeil_def (G : SimpleGraph V) (γ : ℝ) :
    G.fracCapacityCeil γ =
      sSup ((fun r : ℕ ↦ ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
        {r : ℕ | 1 ≤ γ * r}) := by rfl

private lemma fracStrongPow_indepNum_rpow_le_card [Fintype V] (G : SimpleGraph V)
    {γ : ℝ} {r : ℕ} (k : ℕ) (hr : 1 ≤ γ * r) :
    ((G.fracStrongPow r k).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤ Fintype.card V := by
  have hr_ne : r ≠ 0 := fun h0 ↦ by subst h0; norm_num at hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr_ne)
  obtain ⟨s, hs⟩ := (G.fracStrongPow r k).exists_isNIndepSet_indepNum
  have hle_nat : (G.fracStrongPow r k).indepNum ≤ Fintype.card V ^ r := by
    simpa [hs.card_eq, Fintype.card_fun, Fintype.card_fin] using s.card_le_univ
  calc ((G.fracStrongPow r k).indepNum : ℝ) ^ (1 / (r : ℝ))
    _ ≤ ((Fintype.card V : ℝ) ^ r) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle_nat) (by positivity)
    _ = (Fintype.card V : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_pos.ne',
        Real.rpow_one]

/-- On a finite vertex type, the defining supremum set of `G.fracCapacity γ` is bounded above. -/
theorem bddAbove_fracCapacity_set [Finite V] (G : SimpleGraph V) (γ : ℝ) :
    BddAbove ((fun r : ℕ ↦ ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
      {r : ℕ | 1 ≤ γ * r}) := by
  have hfin := Fintype.ofFinite V
  exact ⟨(Fintype.card V : ℝ), fun _ ⟨r, hr, h⟩ ↦
    h ▸ fracStrongPow_indepNum_rpow_le_card G _ hr⟩

/-- On a finite vertex type, the defining supremum set of `G.fracCapacityCeil γ` is bounded
above. -/
theorem bddAbove_fracCapacityCeil_set [Finite V] (G : SimpleGraph V) (γ : ℝ) :
    BddAbove ((fun r : ℕ ↦ ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
      {r : ℕ | 1 ≤ γ * r}) := by
  have hfin := Fintype.ofFinite V
  exact ⟨(Fintype.card V : ℝ), fun _ ⟨r, hr, h⟩ ↦
    h ▸ fracStrongPow_indepNum_rpow_le_card G _ hr⟩

/-- `G.fracCapacity γ` is always nonnegative. -/
theorem fracCapacity_nonneg (G : SimpleGraph V) (γ : ℝ) : 0 ≤ G.fracCapacity γ :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `G.fracCapacityCeil γ` is always nonnegative. -/
theorem fracCapacityCeil_nonneg (G : SimpleGraph V) (γ : ℝ) : 0 ≤ G.fracCapacityCeil γ :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- `G.fracCapacity γ` is bounded above by `Fintype.card V` on any finite graph. -/
theorem fracCapacity_le_card [Fintype V] (G : SimpleGraph V) (γ : ℝ) :
    G.fracCapacity γ ≤ Fintype.card V :=
  Real.sSup_le (fun _ ⟨_, hr, h⟩ ↦ h ▸ fracStrongPow_indepNum_rpow_le_card G _ hr)
    (Nat.cast_nonneg _)

/-- `G.fracCapacityCeil γ` is bounded above by `Fintype.card V` on any finite graph. -/
theorem fracCapacityCeil_le_card [Fintype V] (G : SimpleGraph V) (γ : ℝ) :
    G.fracCapacityCeil γ ≤ Fintype.card V :=
  Real.sSup_le (fun _ ⟨_, hr, h⟩ ↦ h ▸ fracStrongPow_indepNum_rpow_le_card G _ hr)
    (Nat.cast_nonneg _)

/-- Ceiling-rounded fractional capacity never exceeds floor-rounded fractional capacity. -/
theorem fracCapacityCeil_le_fracCapacity [Finite V] (G : SimpleGraph V) (γ : ℝ) :
    G.fracCapacityCeil γ ≤ G.fracCapacity γ := by
  refine Real.sSup_le ?_ (fracCapacity_nonneg G γ)
  rintro _ ⟨r, hr, rfl⟩
  have hind : ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) ≤
      ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) := by
    exact_mod_cast indepNum_anti (fracStrongPow_mono le_rfl r (Nat.floor_le_ceil _))
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hind (by positivity)).trans
    (le_csSup (bddAbove_fracCapacity_set G γ) ⟨r, hr, rfl⟩)

private lemma image_one_eq_shannonCapacity_set (G : SimpleGraph V) (k : ℕ → ℕ)
    (hk : ∀ r : ℕ, k r = r) :
    ((fun r : ℕ ↦ ((G.fracStrongPow r (k r)).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
      {r : ℕ | 1 ≤ (1 : ℝ) * r}) =
      ((fun r : ℕ ↦ ((G.strongPow r).indepNum : ℝ) ^ (1 / (r : ℝ))) '' {r : ℕ | 1 ≤ r}) := by
  ext y; constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, by exact_mod_cast (by simpa using hr : (1 : ℝ) ≤ r), by simp [hk r]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, by simpa using (show (1 : ℝ) ≤ r by exact_mod_cast hr), by simp [hk r]⟩

/-- At `γ = 1`, `G.fracCapacity 1` agrees with `G.shannonCapacity`. -/
@[simp]
theorem fracCapacity_one_eq_shannonCapacity (G : SimpleGraph V) :
    G.fracCapacity 1 = G.shannonCapacity := by
  rw [fracCapacity_def, shannonCapacity_def, image_one_eq_shannonCapacity_set G _ fun r ↦ by simp]

/-- At `γ = 1`, `G.fracCapacityCeil 1` agrees with `G.shannonCapacity`. -/
@[simp]
theorem fracCapacityCeil_one_eq_shannonCapacity (G : SimpleGraph V) :
    G.fracCapacityCeil 1 = G.shannonCapacity := by
  rw [fracCapacityCeil_def, shannonCapacity_def,
    image_one_eq_shannonCapacity_set G _ fun r ↦ by simp]

/-- Graph isomorphism invariance of `SimpleGraph.fracCapacity`. -/
theorem fracCapacity_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (γ : ℝ) : G.fracCapacity γ = H.fracCapacity γ := by
  simp only [fracCapacity_def]
  exact congrArg sSup (Set.image_congr fun r _ ↦ by
    rw [indepNum_eq_of_iso (fracStrongPowCongr e r ⌊γ * r⌋₊)])

/-- Graph isomorphism invariance of `SimpleGraph.fracCapacityCeil`. -/
theorem fracCapacityCeil_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (γ : ℝ) : G.fracCapacityCeil γ = H.fracCapacityCeil γ := by
  simp only [fracCapacityCeil_def]
  exact congrArg sSup (Set.image_congr fun r _ ↦ by
    rw [indepNum_eq_of_iso (fracStrongPowCongr e r ⌈γ * r⌉₊)])

private lemma sSup_fracStrongPow_anti [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (γ : ℝ)
    (k : ℕ → ℕ) (hbdd : BddAbove ((fun r : ℕ ↦
      ((G.fracStrongPow r (k r)).indepNum : ℝ) ^ (1 / (r : ℝ))) '' {r : ℕ | 1 ≤ γ * r})) :
    sSup ((fun r : ℕ ↦ ((H.fracStrongPow r (k r)).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
        {r : ℕ | 1 ≤ γ * r}) ≤
      sSup ((fun r : ℕ ↦ ((G.fracStrongPow r (k r)).indepNum : ℝ) ^ (1 / (r : ℝ))) ''
        {r : ℕ | 1 ≤ γ * r}) := by
  refine Real.sSup_le ?_ (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
    h ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rintro _ ⟨r, hr, rfl⟩
  have hind : ((H.fracStrongPow r (k r)).indepNum : ℝ) ≤
      ((G.fracStrongPow r (k r)).indepNum : ℝ) := by
    exact_mod_cast indepNum_anti (fracStrongPow_mono h r le_rfl)
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hind (by positivity)).trans
    (le_csSup hbdd ⟨r, hr, rfl⟩)

/-- Subgraph antitonicity of `SimpleGraph.fracCapacity`. -/
@[gcongr]
theorem fracCapacity_anti [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (γ : ℝ) :
    H.fracCapacity γ ≤ G.fracCapacity γ :=
  sSup_fracStrongPow_anti h γ _ (bddAbove_fracCapacity_set G γ)

/-- Subgraph antitonicity of `SimpleGraph.fracCapacityCeil`. -/
@[gcongr]
theorem fracCapacityCeil_anti [Finite V] {G H : SimpleGraph V} (h : G ≤ H) (γ : ℝ) :
    H.fracCapacityCeil γ ≤ G.fracCapacityCeil γ :=
  sSup_fracStrongPow_anti h γ _ (bddAbove_fracCapacityCeil_set G γ)

/-- Every finite fractional strong power with `1 ≤ γ * r` gives a lower bound on
`G.fracCapacity γ`. -/
theorem indepNum_rpow_le_fracCapacity [Finite V] (G : SimpleGraph V) {γ : ℝ} {r : ℕ}
    (hr : 1 ≤ γ * r) :
    ((G.fracStrongPow r ⌊γ * r⌋₊).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤ G.fracCapacity γ :=
  le_csSup (bddAbove_fracCapacity_set G γ) ⟨r, hr, rfl⟩

/-- Every finite fractional strong power with `1 ≤ γ * r` gives a lower bound on
`G.fracCapacityCeil γ`. -/
theorem indepNum_rpow_le_fracCapacityCeil [Finite V] (G : SimpleGraph V) {γ : ℝ} {r : ℕ}
    (hr : 1 ≤ γ * r) :
    ((G.fracStrongPow r ⌈γ * r⌉₊).indepNum : ℝ) ^ (1 / (r : ℝ)) ≤ G.fracCapacityCeil γ :=
  le_csSup (bddAbove_fracCapacityCeil_set G γ) ⟨r, hr, rfl⟩

end FracCapacity

/-! ### 3. Fractional Lower-Bound Function -/

section FracLowerBoundFn

/-- The fractional capacity lower-bound density function $f(\gamma, x)$:
equal to $(2^{H_2(\gamma)} x^\gamma)^{-1}$ for $\gamma < x / (x + 1)$ and $(x + 1)^{-1}$
otherwise. -/
noncomputable def fracLowerBoundFn (γ x : ℝ) : ℝ :=
  if γ < x / (x + 1) then (2 ^ Real.qaryEntropyBase 2 γ * x ^ γ)⁻¹ else (x + 1)⁻¹

/-- Definitional unfolding of `SimpleGraph.fracLowerBoundFn`. -/
theorem fracLowerBoundFn_def (γ x : ℝ) :
    fracLowerBoundFn γ x =
      if γ < x / (x + 1) then (2 ^ Real.qaryEntropyBase 2 γ * x ^ γ)⁻¹ else (x + 1)⁻¹ := by
  rfl

/-- For `0 < x`, `SimpleGraph.fracLowerBoundFn γ x` is strictly positive. -/
theorem fracLowerBoundFn_pos {γ x : ℝ} (hx : 0 < x) : 0 < fracLowerBoundFn γ x := by
  rw [fracLowerBoundFn_def]; split_ifs <;> positivity

private lemma rpow_qaryEntropyBase_two_mul_eq_add_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    2 ^ Real.qaryEntropyBase 2 γ * (γ / (1 - γ)) ^ γ = γ / (1 - γ) + 1 := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hx0 : 0 < γ / (1 - γ) := div_pos hγ0 h1mγ
  rw [show γ / (1 - γ) + 1 = (1 - γ)⁻¹ by field_simp [h1mγ.ne']; ring]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow zero_lt_two,
    Real.log_rpow hx0, Real.log_div hγ0.ne' h1mγ.ne', Real.log_inv,
    Real.qaryEntropyBase_eq_logb]
  simp only [Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  push_cast
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero, zero_sub]
  field_simp [hlog2]; ring

/-- For `0 ≤ γ`, `SimpleGraph.fracLowerBoundFn γ` is antitone on `Set.Ioi 0`. -/
theorem fracLowerBoundFn_antitoneOn {γ : ℝ} (hγ : 0 ≤ γ) :
    AntitoneOn (fracLowerBoundFn γ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hratio : x / (x + 1) ≤ y / (y + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [fracLowerBoundFn_def, fracLowerBoundFn_def]
  by_cases hxt : γ < x / (x + 1)
  · simp only [hxt, ↓reduceIte, lt_of_lt_of_le hxt hratio]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxy hγ) (by positivity))
  · by_cases hyt : γ < y / (y + 1)
    · simp only [hxt, ↓reduceIte, hyt]
      have hxt_le : x / (x + 1) ≤ γ := not_lt.mp hxt
      have hγ_pos : 0 < γ := (div_pos hx0 (by linarith)).trans_le hxt_le
      have hγ_lt : γ < 1 := hyt.trans ((div_lt_one (by linarith)).mpr (by linarith))
      have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt
      let x₀ : ℝ := γ / (1 - γ)
      have hx₀_pos : 0 < x₀ := div_pos hγ_pos h1mγ
      have hx_le_x₀ : x ≤ x₀ := by
        rw [div_le_iff₀ (by linarith)] at hxt_le
        dsimp [x₀]; rw [le_div_iff₀ h1mγ]; linarith
      have hx₀_lt_y : x₀ < y := by
        rw [lt_div_iff₀ (by linarith)] at hyt
        dsimp [x₀]; rw [div_lt_iff₀ h1mγ]; linarith
      have hbridge : (2 ^ Real.qaryEntropyBase 2 γ * x₀ ^ γ)⁻¹ = (x₀ + 1)⁻¹ := by
        rw [rpow_qaryEntropyBase_two_mul_eq_add_one hγ_pos hγ_lt]
      have hstep1 : (2 ^ Real.qaryEntropyBase 2 γ * y ^ γ)⁻¹ ≤
          (2 ^ Real.qaryEntropyBase 2 γ * x₀ ^ γ)⁻¹ := inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀_pos.le hx₀_lt_y.le hγ) (by positivity))
      exact hstep1.trans (hbridge.trans_le (inv_anti₀ (by linarith) (by linarith)))
    · simp only [hxt, ↓reduceIte, hyt]
      exact inv_anti₀ (by linarith) (by linarith)

/-- At `γ = 1` and `0 ≤ x`, `SimpleGraph.fracLowerBoundFn 1 x = (x + 1)⁻¹`. -/
theorem fracLowerBoundFn_one {x : ℝ} (hx : 0 ≤ x) :
    fracLowerBoundFn 1 x = (x + 1)⁻¹ := by
  rw [fracLowerBoundFn_def]
  have hlt : ¬ (1 < x / (x + 1)) := not_lt.mpr ((div_le_one (by positivity)).mpr (by linarith))
  simp [hlt]

/-- When `0 < γ ≤ 1 / 2` and `1 ≤ x`, `SimpleGraph.fracLowerBoundFn γ x` takes the entropy form
`(2 ^ Real.qaryEntropyBase 2 γ * x ^ γ)⁻¹`. -/
theorem fracLowerBoundFn_eq_of_le_half {γ x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hx : 1 ≤ x) :
    fracLowerBoundFn γ x = (2 ^ Real.qaryEntropyBase 2 γ * x ^ γ)⁻¹ := by
  rw [fracLowerBoundFn_def]
  have hhalf : 1 / 2 ≤ x / (x + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
  rcases eq_or_lt_of_le (hγ1.trans hhalf) with heq | hlt
  · have hx1 : x = 1 := by
      have h1 : γ = 1 / 2 := by linarith
      rw [h1, eq_div_iff (by positivity)] at heq; linarith
    have hγh : γ = 1 / 2 := by rw [hx1] at heq; linarith
    subst hγh hx1
    split_ifs with hbad
    · exfalso; norm_num at hbad
    · rw [Real.qaryEntropyBase_two_half]; norm_num
  · simp [hlt]

end FracLowerBoundFn

end SimpleGraph
