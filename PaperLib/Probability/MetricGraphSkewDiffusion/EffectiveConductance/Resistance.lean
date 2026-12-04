module

public import PaperLib.Probability.MetricGraphSkewDiffusion.EffectiveConductance.DirichletEnergy

/-!
# Series–Parallel Conductance Laws and Variational Effective Resistance

Exact continuum Dirichlet energy minimization on parallel $m$-bridge and series two-edge metric
multigraphs, walk resistance and loop erasure, variational discrete and continuum effective
conductance and effective resistance, and nontrivial conductance-harmonicity witnesses.

## Main declarations

- `MetricGraph.parallelBridgeGraph`, `MetricGraph.parallelBridge_min_continuumDirichletEnergy`,
  `MetricGraph.seriesTwoEdgeGraph`, `MetricGraph.isConnected_seriesTwoEdgeGraph`,
  `MetricGraph.seriesTwoEdge_unique_harmonic_and_min_energy`
- `MetricGraph.Walk.resistance`, `MetricGraph.Walk.resistance_append`,
  `MetricGraph.Walk.resistance_nonneg`, `MetricGraph.Walk.resistance_pos_of_ne`
- `MetricGraph.effectiveConductance`, `MetricGraph.effectiveResistance`,
  `MetricGraph.effectiveConductance_symm`, `MetricGraph.effectiveResistance_symm`,
  `MetricGraph.inv_walk_resistance_le_effectiveConductance`, `MetricGraph.effectiveConductance_pos`,
  `MetricGraph.effectiveConductance_eq_sInf_continuum`, `MetricGraph.effectiveResistance_nonneg`,
  `MetricGraph.effectiveResistance_pos`, `MetricGraph.effectiveResistance_le_walk_resistance`,
  `MetricGraph.sq_sub_le_effectiveResistance_mul_discreteDirichletEnergy`
- `MetricGraph.exists_conductanceHarmonic_witnesses_nontrivial`
-/

@[expose] public section

open Set Real

namespace MetricGraph

variable {V BEdge Ray : Type*}

section SeriesAndParallelLaws

/-- Parallel $m$-bridge metric graph $\mathcal{G}_{\mathrm{b}}(m; \ell)$ on `Bool` vertices with $m$
parallel edges `Fin m` from `false` to `true` of lengths $\ell_i > 0$. -/
def parallelBridgeGraph (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) : MetricGraph Bool (Fin m) Empty
    := ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) ℓ hℓ Empty.elim

/-- Definitional unfolding of `parallelBridgeGraph`. -/
lemma parallelBridgeGraph_def (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) : parallelBridgeGraph m ℓ
    hℓ = ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) ℓ hℓ Empty.elim := rfl

/-- Every edge of `parallelBridgeGraph` starts at `false`. -/
@[simp, grind =] lemma parallelBridgeGraph_src (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin
    m) : (parallelBridgeGraph m ℓ hℓ).src i = false := rfl

/-- Every edge of `parallelBridgeGraph` terminates at `true`. -/
@[simp, grind =] lemma parallelBridgeGraph_tgt (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i : Fin
    m) : (parallelBridgeGraph m ℓ hℓ).tgt i = true := rfl

/-- The length of edge `i` in `parallelBridgeGraph` is `ℓ i`. -/
@[simp, grind =] lemma parallelBridgeGraph_edgeLen (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) (i :
    Fin m) : (parallelBridgeGraph m ℓ hℓ).edgeLen i = ℓ i := rfl

/-- Parallel $m$-bridge conductance law: minimum continuum Dirichlet energy with $u(v_L)=0$,
$u(v_R)=1$ equals $\sum_i \gamma_i / \ell_i$, attained uniquely on closed edges by $t / \ell_i$. -/
theorem parallelBridge_min_continuumDirichletEnergy (m : ℕ) (ℓ : Fin m → ℝ) (hℓ : ∀ i, 0 < ℓ i) {γ :
    Fin m → ℝ} (hγ : ∀ i, 0 < γ i) :
    let G := parallelBridgeGraph m ℓ hℓ
    let uStar : G.Point → ℝ := G.affineExtension (fun b ↦ if b then 1 else 0)
    G.HasC1EdgeProfiles uStar ∧ uStar (.vertex false)
    = 0 ∧ uStar (.vertex true) = 1 ∧ G.continuumDirichletEnergy γ uStar = ∑ i : Fin m, γ i / ℓ i ∧
    (∀ u : G.Point → ℝ, G.HasC1EdgeProfiles u → u (.vertex false) = 0 → u (.vertex true) = 1 → (∑ i
    : Fin m, γ i / ℓ i ≤ G.continuumDirichletEnergy γ u ∧ (G.continuumDirichletEnergy γ u = ∑ i :
    Fin m, γ i / ℓ i ↔ ∀ i : Fin m, ∀ t ∈ Icc 0 (ℓ i), u (G.edgeMap i t) = t / ℓ i))) := by
  intro G uStar
  have hdisc : G.discreteDirichletEnergy γ (fun b ↦ if b then 1 else 0) = ∑ i : Fin m, γ i / ℓ i :=
    by
      rw [discreteDirichletEnergy_def]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [G, discreteEdgeConductance_apply]
  refine ⟨G.hasC1EdgeProfiles_affineExtension _, by simp [uStar], by simp [uStar],
    (G.continuumDirichletEnergy_affineExtension γ _).trans hdisc, fun u hu hu0 hu1 ↦ ?_⟩
  obtain ⟨U, hU⟩ := G.hasC1EdgeProfiles_iff.mp hu
  have hφu : (fun b : Bool ↦ u (.vertex b)) = fun b ↦ if b then 1 else 0 := by
    ext b; cases b <;> simp [hu0, hu1]
  have hle := G.discreteDirichletEnergy_le_continuumDirichletEnergy (fun i ↦ (hγ i).le) (fun i ↦ (hU
    i).1) (fun i ↦ (hU i).2)
  rw [hφu, hdisc] at hle; refine ⟨hle, ?_⟩
  rw [← hdisc, ← hφu, G.continuumDirichletEnergy_eq_discreteDirichletEnergy_iff hγ (fun i ↦ (hU
    i).1) (fun i ↦ (hU i).2)]
  refine forall_congr' fun i ↦ forall₂_congr fun t ht ↦ ?_
  have ht' : t ∈ Icc 0 (G.edgeLen i) := ht
  rw [hφu, G.affineExtension_edgeMap _ i ht']; simp [G]

/-- Series two-edge metric graph on `Fin 3` vertices and `Bool` edges (`false` from `0` to `1` of
length $\ell_1 > 0$, `true` from `1` to `2` of length $\ell_2 > 0$). -/
def seriesTwoEdgeGraph (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) : MetricGraph (Fin 3) Bool Empty :=
    ofEdgeLen (fun b ↦ if b then 1 else 0) (fun b ↦ if b then 2 else 1) (fun b ↦ if b then ℓ₂ else
    ℓ₁) (fun b ↦ by cases b <;> simpa) Empty.elim

/-- Definitional unfolding of `seriesTwoEdgeGraph`. -/
lemma seriesTwoEdgeGraph_def (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) : seriesTwoEdgeGraph ℓ₁ ℓ₂
    hℓ₁ hℓ₂ = ofEdgeLen (fun b ↦ if b then 1 else 0) (fun b ↦ if b then 2 else 1) (fun b ↦ if b then
    ℓ₂ else ℓ₁) (fun b ↦ by cases b <;> simpa) Empty.elim := rfl

/-- The first edge `false` of `seriesTwoEdgeGraph` starts at vertex `0`. -/
@[simp, grind =] lemma seriesTwoEdgeGraph_src_false (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).src false = 0 := rfl

/-- The second edge `true` of `seriesTwoEdgeGraph` starts at vertex `1`. -/
@[simp, grind =] lemma seriesTwoEdgeGraph_src_true (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).src true = 1 := rfl

/-- The first edge `false` of `seriesTwoEdgeGraph` terminates at vertex `1`. -/
@[simp, grind =] lemma seriesTwoEdgeGraph_tgt_false (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).tgt false = 1 := rfl

/-- The second edge `true` of `seriesTwoEdgeGraph` terminates at vertex `2`. -/
@[simp, grind =] lemma seriesTwoEdgeGraph_tgt_true (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).tgt true = 2 := rfl

/-- The length of the first edge `false` in `seriesTwoEdgeGraph` is `ℓ₁`. -/
@[simp, grind =] lemma seriesTwoEdgeGraph_edgeLen_false (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).edgeLen false = ℓ₁ := rfl

/-- The length of the second edge `true` in `seriesTwoEdgeGraph` is `ℓ₂`. -/
@[simp, grind =] lemma seriesTwoEdgeGraph_edgeLen_true (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).edgeLen true = ℓ₂ := rfl

/-- `seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂` is connected. -/
theorem isConnected_seriesTwoEdgeGraph (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).IsConnected := by
  let G := seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂
  have hp01 : G.Walk 0 1 := .consFwd false rfl rfl (.nil 1)
  have hp12 : G.Walk 1 2 := .consFwd true rfl rfl (.nil 2)
  have hp02 : G.Walk 0 2 := hp01.append hp12
  refine ⟨⟨0⟩, fun u v ↦ ?_⟩; fin_cases u <;> fin_cases v <;>
    first | exact ⟨.nil _⟩ | exact ⟨hp01⟩ | exact ⟨hp12⟩ | exact ⟨hp02⟩
          | exact ⟨hp01.reverse⟩ | exact ⟨hp12.reverse⟩ | exact ⟨hp02.reverse⟩

private lemma seriesTwoEdge_laplacian_at_one {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (γ : Bool →
    ℝ) (φ : Fin 3 → ℝ) : (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).discreteConductanceLaplacian γ φ 1 = (γ
    true / ℓ₂) * (φ 2 - φ 1) + (γ false / ℓ₁) * (φ 0 - φ 1) := by
  rw [(seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).discreteConductanceLaplacian_def]
  have h1 : (Finset.univ.filter fun e : Bool ↦ (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).src e = 1) =
      {true} := by ext b; cases b <;> simp
  have h2 : (Finset.univ.filter fun e : Bool ↦ (seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂).tgt e = 1) =
      {false} := by ext b; cases b <;> simp
  rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]; simp [discreteEdgeConductance_apply]

/-- Series two-edge conductance law: unique $\gamma$-Kirchhoff harmonic function on $\{1\}$ with
$u(v_0)=0$ and $u(v_2)=1$ has $u(v_1) = \frac{\gamma_2/\ell_2}{\gamma_1/\ell_1 + \gamma_2/\ell_2}$
and achieves minimum energy $\frac{(\gamma_1/\ell_1)(\gamma_2/\ell_2)}{\gamma_1/\ell_1 +
\gamma_2/\ell_2} = \frac{1}{\ell_1/\gamma_1 + \ell_2/\gamma_2}$. -/
theorem seriesTwoEdge_unique_harmonic_and_min_energy (ℓ₁ ℓ₂ : ℝ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) {γ :
    Bool → ℝ} (hγ : ∀ b, 0 < γ b) : let G := seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁ hℓ₂;
    let C₁ := γ false / ℓ₁; let C₂ := γ true / ℓ₂; let vMid := C₂ / (C₁ + C₂);
    let φStar : Fin 3 → ℝ := ![0, vMid, 1]; let uStar : G.Point → ℝ := G.affineExtension φStar;
    G.IsContinuumConductanceHarmonicOn γ {1} uStar ∧
    uStar (.vertex 0) = 0 ∧ uStar (.vertex 1) = vMid ∧ uStar (.vertex 2) = 1 ∧
    G.continuumDirichletEnergy γ uStar = (C₁ * C₂) / (C₁ + C₂) ∧ (C₁ * C₂) / (C₁ + C₂) = 1 / (ℓ₁ / γ
    false + ℓ₂ / γ true) ∧ (∀ u : G.Point → ℝ, G.IsContinuumConductanceHarmonicOn γ {1} u → u
    (.vertex 0) = 0 → u (.vertex 2) = 1 → u = uStar) ∧ (∀ w : G.Point → ℝ, G.HasC1EdgeProfiles w → w
    (.vertex 0) = 0 → w (.vertex 2) = 1 → (C₁ * C₂) / (C₁ + C₂) ≤ G.continuumDirichletEnergy γ w) :=
    by
  intro G C₁ C₂ vMid φStar uStar
  have hCsum : 0 < C₁ + C₂ := add_pos (div_pos (hγ false) hℓ₁) (div_pos (hγ true) hℓ₂)
  have hφ0 : φStar 0 = 0 := rfl; have hφ1 : φStar 1 = vMid := rfl; have hφ2 : φStar 2 = 1 := rfl
  have hdiscStar : G.IsDiscreteConductanceHarmonicOn γ {1} φStar :=
    G.isDiscreteConductanceHarmonicOn_iff.mpr fun v hv ↦ by
      rw [mem_singleton_iff.mp hv, seriesTwoEdge_laplacian_at_one hℓ₁ hℓ₂ γ φStar, hφ0, hφ1, hφ2]
      change C₂ * (1 - vMid) + C₁ * (0 - vMid) = 0
      dsimp only [vMid]; have hne := hCsum.ne'; field_simp [hne]; ring
  have hharmStar : G.IsContinuumConductanceHarmonicOn γ {1} uStar :=
    (G.isContinuumConductanceHarmonicOn_iff_affine_and_discrete hγ {1}
    (G.hasC1EdgeProfiles_affineExtension φStar)).mpr ⟨fun _ _ _ ↦ rfl, hdiscStar⟩
  have henergyStar : G.continuumDirichletEnergy γ uStar = (C₁ * C₂) / (C₁ + C₂) := by
    rw [G.continuumDirichletEnergy_affineExtension, discreteDirichletEnergy_def, Fintype.sum_bool]
    simp only [G, seriesTwoEdgeGraph_src_false, seriesTwoEdgeGraph_tgt_false,
      seriesTwoEdgeGraph_edgeLen_false, seriesTwoEdgeGraph_src_true, seriesTwoEdgeGraph_tgt_true,
      seriesTwoEdgeGraph_edgeLen_true, discreteEdgeConductance_apply, hφ0, hφ1, hφ2]
    have hlhs : (γ true / ℓ₂) * (1 - vMid) ^ 2 + (γ false / ℓ₁) * (vMid - 0) ^ 2 = C₂ * (1 - vMid) ^
      2 + C₁ * (vMid - 0) ^ 2 := rfl
    rw [hlhs]; dsimp only [vMid]; have hne := hCsum.ne'; field_simp [hne]; ring
  have hrecip : (C₁ * C₂) / (C₁ + C₂) = 1 / (ℓ₁ / γ false + ℓ₂ / γ true) := by
    dsimp only [C₁, C₂]
    have hsum_ne := (add_pos (div_pos hℓ₁ (hγ false)) (div_pos hℓ₂ (hγ true))).ne'
    have hℓ₁_ne := hℓ₁.ne'; have hℓ₂_ne := hℓ₂.ne'
    have hγ₁_ne := (hγ false).ne'; have hγ₂_ne := (hγ true).ne'
    field_simp [hℓ₁_ne, hℓ₂_ne, hγ₁_ne, hγ₂_ne, hCsum.ne', hsum_ne]; ring
  refine ⟨hharmStar, by simp [uStar, hφ0], by simp [uStar, hφ1], by simp [uStar, hφ2], henergyStar,
    hrecip, fun u hu hu0 hu2 ↦ ?_, fun w hw hw0 hw2 ↦ ?_⟩
  · obtain ⟨⟨U, hU⟩, _⟩ := G.isContinuumConductanceHarmonicOn_iff.mp hu
    obtain ⟨haff, hdisc⟩ := (G.isContinuumConductanceHarmonicOn_iff_affine_and_discrete hγ {1}
      (G.hasC1EdgeProfiles_iff.mpr ⟨U, fun e ↦ ⟨(hU e).1.of_le one_le_two, (hU e).2.1⟩⟩)).mp hu
    have hlap1 := (G.isDiscreteConductanceHarmonicOn_iff.mp hdisc) 1 (mem_singleton 1)
    rw [seriesTwoEdge_laplacian_at_one hℓ₁ hℓ₂ γ (fun v ↦ u (.vertex v)), hu0, hu2] at hlap1
    change C₂ * (1 - u (.vertex 1)) + C₁ * (0 - u (.vertex 1)) = 0 at hlap1
    have hu1 : u (.vertex 1) = vMid := by dsimp only [vMid]; rw [eq_div_iff hCsum.ne']; linarith
    have hφeq : (fun v ↦ u (.vertex v)) = φStar := by ext v; fin_cases v <;> assumption
    exact funext_of_edgeRestriction_of_rayRestriction (isConnected_seriesTwoEdgeGraph ℓ₁ ℓ₂ hℓ₁
      hℓ₂).isPreconnected ⟨.inl false⟩
      (fun e ↦ funext fun ⟨t, ht⟩ ↦ by dsimp only [edgeRestriction_apply]; rw [haff e t ht, hφeq])
      (fun r ↦ Empty.elim r)
  · rw [← henergyStar]
    refine (G.isContinuumConductanceHarmonicOn_iff_min_energy hγ {1}
      (G.hasC1EdgeProfiles_affineExtension φStar)).mp hharmStar w hw fun v hv ↦ ?_
    fin_cases v <;> first | exact hw0 | exact hw2 | exact False.elim (hv (mem_singleton 1))

end SeriesAndParallelLaws

section EffectiveResistance

/-- Electrical resistance $\sum_{k=1}^n \ell_{e_k} / \gamma(e_k)$ along `p : G.Walk u v`. -/
noncomputable def Walk.resistance {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil _ => 0
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p => G.edgeLen e / γ e + p.resistance γ

/-- Casewise unfolding of `Walk.resistance`. -/
lemma Walk.resistance_def {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) {u v : V}
    (p : G.Walk u v) : p.resistance γ = match p with
      | .nil _ => 0
      | .consFwd e _ _ q | .consBwd e _ _ q => G.edgeLen e / γ e + q.resistance γ := by
  cases p <;> rfl

/-- The empty walk has zero resistance. -/
@[simp, grind =] lemma Walk.resistance_nil {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) (u : V) :
    (Walk.nil (G := G) u).resistance γ = 0 := rfl

/-- Resistance of a walk prepended by a forward edge `e`. -/
@[simp, grind =] lemma Walk.resistance_consFwd {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) {u v w
    : V} (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (p : G.Walk v w) : (Walk.consFwd e hs ht
    p).resistance γ = G.edgeLen e / γ e + p.resistance γ := rfl

/-- Resistance of a walk prepended by a backward edge `e`. -/
@[simp, grind =] lemma Walk.resistance_consBwd {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) {u v w
    : V} (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (p : G.Walk v w) : (Walk.consBwd e ht hs
    p).resistance γ = G.edgeLen e / γ e + p.resistance γ := rfl

/-- Resistance is additive under walk concatenation `Walk.append`. -/
@[simp, grind =] lemma Walk.resistance_append {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) {u v w :
    V} (p : G.Walk u v) (q : G.Walk v w) : (p.append q).resistance γ = p.resistance γ + q.resistance
    γ := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, add_assoc]

/-- Walk resistance is nonnegative whenever all edge conductivities satisfy $\gamma(e) \ge 0$. -/
lemma Walk.resistance_nonneg {G : MetricGraph V BEdge Ray} {γ : BEdge → ℝ} (hγ : ∀ e, 0 ≤ γ e) {u v
    : V} (p : G.Walk u v) : 0 ≤ p.resistance γ := by
  induction p with
  | nil _ => exact le_rfl
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih =>
    exact add_nonneg (div_nonneg (G.edgeLen_nonneg e) (hγ e)) ih

/-- Walk resistance is strictly positive between distinct vertices when $\gamma > 0$. -/
lemma Walk.resistance_pos_of_ne {G : MetricGraph V BEdge Ray} {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) {u
    v : V} (huv : u ≠ v) (p : G.Walk u v) : 0 < p.resistance γ := by
  cases p with
  | nil _ => exact False.elim (huv rfl)
  | consFwd e _ _ q | consBwd e _ _ q =>
    exact add_pos_of_pos_of_nonneg (div_pos (G.edgeLen_pos e) (hγ e)) (q.resistance_nonneg fun e' ↦
      (hγ e').le)

private def Walk.edgeList {G : MetricGraph V BEdge Ray} : ∀ {u v : V}, G.Walk u v → List BEdge
  | _, _, .nil _ => []
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p => e :: p.edgeList

private def Walk.vertices {G : MetricGraph V BEdge Ray} : ∀ {u v : V}, G.Walk u v → List V
  | _, _, .nil u => [u]
  | u, _, .consFwd _ _ _ p | u, _, .consBwd _ _ _ p => u :: p.vertices

private lemma Walk.resistance_eq_sum_edgeList {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) {u v :
    V} (p : G.Walk u v) : p.resistance γ = (p.edgeList.map fun e ↦ G.edgeLen e / γ e).sum := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih =>
    simp [Walk.edgeList, Walk.resistance, ih]

private noncomputable def Walk.energySum {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ)
    (φ : V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil _ => 0
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p =>
      G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ (G.src e)) ^ 2 + p.energySum γ φ

private lemma Walk.energySum_nonneg {G : MetricGraph V BEdge Ray} {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ
    e) (φ : V → ℝ) {u v : V} (p : G.Walk u v) : 0 ≤ p.energySum γ φ := by
  induction p with
  | nil _ => exact le_rfl
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih =>
    exact add_nonneg (mul_nonneg (G.discreteEdgeConductance_pos (hγ e)).le (sq_nonneg _)) ih

private lemma Walk.energySum_eq_sum_edgeList {G : MetricGraph V BEdge Ray} (γ : BEdge → ℝ) (φ : V →
    ℝ) {u v : V} (p : G.Walk u v) : p.energySum γ φ = (p.edgeList.map fun e ↦
    G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ (G.src e)) ^ 2).sum := by
  induction p with | nil _ => rfl | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih =>
    simp [Walk.edgeList, Walk.energySum, ih]

private lemma two_term_cauchy_schwarz {r₁ r₂ g₁ g₂ h₁ h₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hh₁ : 0
    ≤ h₁) (hh₂ : 0 ≤ h₂) (ht₁ : r₁ ^ 2 ≤ g₁ * h₁) (ht₂ : r₂ ^ 2 ≤ g₂ * h₂) : (r₁ + r₂) ^ 2 ≤ (g₁ +
    g₂) * (h₁ + h₂) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ) (r := fun b : Bool ↦ if b
    then r₂ else r₁) (f := fun b ↦ if b then g₂ else g₁)
    (g := fun b ↦ if b then h₂ else h₁) (fun b _ ↦ by cases b <;> assumption)
    (fun b _ ↦ by cases b <;> assumption) (fun b _ ↦ by cases b <;> assumption)
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_comm r₂ r₁, add_comm g₂ g₁,
    add_comm h₂ h₁] using hcs

private lemma Walk.sq_sub_le_resistance_mul_energySum {G : MetricGraph V BEdge Ray} {γ : BEdge → ℝ}
    (hγ : ∀ e, 0 < γ e) (φ : V → ℝ) {u v : V} (p : G.Walk u v) : (φ v - φ u) ^ 2 ≤ p.resistance γ *
    p.energySum γ φ := by
  induction p with
  | nil _ => simp [Walk.energySum]
  | @consFwd u' v' w' e hs ht q ih | @consBwd u' v' w' e ht hs q ih =>
    have hstep : (φ v' - φ u') ^ 2 = (G.edgeLen e / γ e) *
        (G.discreteEdgeConductance γ e * (φ (G.tgt e) - φ (G.src e)) ^ 2) := by
      rw [discreteEdgeConductance_apply, ← mul_assoc, div_mul_div_comm, mul_comm (G.edgeLen e),
        div_self (mul_ne_zero (hγ e).ne' (G.edgeLen_ne_zero e)), one_mul]; subst hs ht; ring
    exact (show (φ w' - φ u') ^ 2 = ((φ v' - φ u') + (φ w' - φ v')) ^ 2 by ring).trans_le <|
      two_term_cauchy_schwarz (div_nonneg (G.edgeLen_nonneg e) (hγ e).le) (q.resistance_nonneg fun
        e' ↦ (hγ e').le) (mul_nonneg (G.discreteEdgeConductance_pos (hγ e)).le (sq_nonneg _))
        (q.energySum_nonneg hγ φ) hstep.le ih

private lemma Walk.head_mem_vertices {G : MetricGraph V BEdge Ray} {u v : V} (p : G.Walk u v) : u ∈
    p.vertices := by cases p <;> simp [Walk.vertices]

private lemma Walk.mem_vertices_of_mem_edgeList {G : MetricGraph V BEdge Ray} {u v : V}
    (p : G.Walk u v) {e : BEdge} (he : e ∈ p.edgeList) :
    G.src e ∈ p.vertices ∧ G.tgt e ∈ p.vertices := by
  induction p with
  | nil _ => exact False.elim (List.not_mem_nil he)
  | consFwd _ hs ht r ih | consBwd _ ht hs r ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · first | exact ⟨by simp [Walk.vertices, hs], List.mem_cons_of_mem _ (ht ▸ r.head_mem_vertices)⟩
            | exact ⟨List.mem_cons_of_mem _ (hs ▸ r.head_mem_vertices), by simp [Walk.vertices, ht]⟩
    · exact ⟨List.mem_cons_of_mem _ (ih he').1, List.mem_cons_of_mem _ (ih he').2⟩

private lemma Walk.nodup_edgeList_of_nodup_vertices {G : MetricGraph V BEdge Ray} :
    ∀ {u v : V} (p : G.Walk u v), p.vertices.Nodup → p.edgeList.Nodup
  | _, _, .nil _, _ => List.nodup_nil
  | _, _, .consFwd _ hs _ p, hnd => let ⟨h1, h2⟩ := List.nodup_cons.mp hnd; List.nodup_cons.mpr
      ⟨fun he ↦ h1 (hs ▸ (p.mem_vertices_of_mem_edgeList he).1),
        p.nodup_edgeList_of_nodup_vertices h2⟩
  | _, _, .consBwd _ ht _ p, hnd => let ⟨h1, h2⟩ := List.nodup_cons.mp hnd; List.nodup_cons.mpr
      ⟨fun he ↦ h1 (ht ▸ (p.mem_vertices_of_mem_edgeList he).2),
        p.nodup_edgeList_of_nodup_vertices h2⟩

private lemma Walk.exists_suffix_from_vertices {G : MetricGraph V BEdge Ray} {w v : V}
    (p : G.Walk w v) {z : V} (hz : z ∈ p.vertices) : ∃ q : G.Walk z v, q.edgeList.Sublist
    p.edgeList ∧ q.vertices.Sublist p.vertices ∧ q.edgeList.length ≤ p.edgeList.length := by
  induction p with
  | nil _ => simp only [Walk.vertices, List.mem_singleton] at hz; subst hz
             exact ⟨.nil z, .refl _, .refl _, le_rfl⟩
  | consFwd e hs ht r ih | consBwd e ht hs r ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · first | exact ⟨.consFwd e hs ht r, .refl _, .refl _, le_rfl⟩
            | exact ⟨.consBwd e ht hs r, .refl _, .refl _, le_rfl⟩
    · obtain ⟨q, hE, hV, hlen⟩ := ih hz'
      exact ⟨q, hE.trans (List.sublist_cons_self _ _), hV.trans (List.sublist_cons_self _ _),
        Nat.le_succ_of_le hlen⟩

private lemma Walk.exists_suffix_from {G : MetricGraph V BEdge Ray} {u v : V} (p : G.Walk u v) {z :
    V} (hz : z ∈ p.vertices.tail) : ∃ q : G.Walk z v, q.edgeList.Sublist p.edgeList ∧
    q.vertices.Sublist p.vertices ∧ q.edgeList.length < p.edgeList.length := by
  cases p with
  | nil _ => simp [Walk.vertices] at hz
  | consFwd _ _ _ r | consBwd _ _ _ r =>
    obtain ⟨q, hE, hV, hlen⟩ := r.exists_suffix_from_vertices hz
    exact ⟨q, hE.trans (List.sublist_cons_self _ _), hV.trans (List.sublist_cons_self _ _),
      Nat.lt_succ_of_le hlen⟩

private lemma Walk.loop_erase_aux {G : MetricGraph V BEdge Ray} :
    ∀ (n : ℕ) {u v : V} (p : G.Walk u v), p.edgeList.length ≤ n → ∃ q : G.Walk u v,
      q.edgeList.Sublist p.edgeList ∧ q.vertices.Sublist p.vertices ∧ q.vertices.Nodup
  | 0, u, _, p, hn => by
    cases p with
    | nil _ => exact ⟨.nil u, List.Sublist.refl [], List.Sublist.refl [u], List.nodup_singleton u⟩
    | consFwd _ _ _ _ | consBwd _ _ _ _ => simp [Walk.edgeList] at hn
  | n + 1, u, v, p, hn => by
    classical
    by_cases hu : u ∈ p.vertices.tail
    · obtain ⟨p', hE', hV', hlt⟩ := p.exists_suffix_from hu
      obtain ⟨q, hE, hV, hnd⟩ := Walk.loop_erase_aux n p' (Nat.lt_succ_iff.mp (hlt.trans_le hn))
      exact ⟨q, hE.trans hE', hV.trans hV', hnd⟩
    · cases p with
      | nil _ => exact ⟨.nil u, List.Sublist.refl [], List.Sublist.refl [u], List.nodup_singleton u⟩
      | consFwd e hs ht r | consBwd e ht hs r =>
        obtain ⟨q, hE, hV, hnd⟩ := Walk.loop_erase_aux n r (Nat.le_of_succ_le_succ hn)
        have hnd' := List.nodup_cons.mpr ⟨fun hmem ↦ hu (hV.subset hmem), hnd⟩
        first | exact ⟨.consFwd e hs ht q, .cons_cons e hE, .cons_cons u hV, hnd'⟩
              | exact ⟨.consBwd e ht hs q, .cons_cons e hE, .cons_cons u hV, hnd'⟩

private lemma list_sum_map_le_of_sublist_nonneg {α : Type*} {l₁ l₂ : List α} (hsub : l₁.Sublist l₂)
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

private lemma Walk.sq_sub_le_resistance_mul_discreteDirichletEnergy {G : MetricGraph V BEdge Ray}
    [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) (φ : V → ℝ) {u v : V} (p : G.Walk u v) : (φ
    v - φ u) ^ 2 ≤ p.resistance γ * G.discreteDirichletEnergy γ φ := by
  classical
  obtain ⟨q, hsubE, _, hndV⟩ := Walk.loop_erase_aux p.edgeList.length p le_rfl
  have hndE : q.edgeList.Nodup := q.nodup_edgeList_of_nodup_vertices hndV
  have hres_le : q.resistance γ ≤ p.resistance γ := by
    rw [q.resistance_eq_sum_edgeList, p.resistance_eq_sum_edgeList]
    exact list_sum_map_le_of_sublist_nonneg hsubE fun e ↦ div_nonneg (G.edgeLen_nonneg e) (hγ e).le
  have henergy_le : q.energySum γ φ ≤ G.discreteDirichletEnergy γ φ := by
    rw [q.energySum_eq_sum_edgeList, discreteDirichletEnergy_def, ← List.sum_toFinset _ hndE]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ mul_nonneg
      (G.discreteEdgeConductance_pos (hγ e)).le (sq_nonneg _)
  exact (q.sq_sub_le_resistance_mul_energySum hγ φ).trans <| mul_le_mul hres_le henergy_le
    (q.energySum_nonneg hγ φ) (p.resistance_nonneg fun e ↦ (hγ e).le)

variable (G : MetricGraph V BEdge Ray)

/-- Variational effective conductance $C_{\mathrm{eff}}(a, b) =
\inf\{\mathcal{E}_{\mathrm{disc}}(\phi) : \phi(a)=0,\; \phi(b)=1\}$. -/
noncomputable def effectiveConductance [Fintype BEdge] (γ : BEdge → ℝ) (a b : V) : ℝ := sInf
    (G.discreteDirichletEnergy γ '' {φ : V → ℝ | φ a = 0 ∧ φ b = 1})

/-- Definitional unfolding of `effectiveConductance`. -/
lemma effectiveConductance_def [Fintype BEdge] (γ : BEdge → ℝ) (a b : V) : G.effectiveConductance γ
    a b = sInf (G.discreteDirichletEnergy γ '' {φ : V → ℝ | φ a = 0 ∧ φ b = 1}) := rfl

/-- Variational effective resistance $R_{\mathrm{eff}}(a, b)$ ($0$ on diagonal, $C_{\mathrm{eff}}(a,
b)^{-1}$ for $a \ne b$). -/
noncomputable def effectiveResistance [Fintype BEdge] (γ : BEdge → ℝ) (a b : V) : ℝ := by
  classical exact if a = b then 0 else (G.effectiveConductance γ a b)⁻¹

/-- Definitional case split for `effectiveResistance`. -/
lemma effectiveResistance_def [Fintype BEdge] [DecidableEq V] (γ : BEdge → ℝ) (a b : V) :
    G.effectiveResistance γ a b = if a = b then 0 else (G.effectiveConductance γ a b)⁻¹ := by
  dsimp only [effectiveResistance]; split_ifs <;> rfl

/-- Effective resistance from a vertex to itself is zero. -/
@[simp, grind =] lemma effectiveResistance_self [Fintype BEdge] (γ : BEdge → ℝ) (a : V) :
    G.effectiveResistance γ a a = 0 := by simp [effectiveResistance]

/-- For distinct vertices $a \ne b$, $R_{\mathrm{eff}}(a, b) = C_{\mathrm{eff}}(a, b)^{-1}$. -/
lemma effectiveResistance_of_ne [Fintype BEdge] (γ : BEdge → ℝ) {a b : V} (hab : a ≠ b) :
    G.effectiveResistance γ a b = (G.effectiveConductance γ a b)⁻¹ := by
  simp [effectiveResistance, hab]

private lemma admPotentials_nonempty {a b : V} (hab : a ≠ b) : ({φ : V → ℝ | φ a = 0 ∧ φ b =
    1}).Nonempty := by
  classical exact ⟨fun v ↦ if v = b then 1 else 0, by simp [hab], by simp⟩

private lemma bddBelow_admEnergies [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 ≤ γ e) (a b : V) :
    BddBelow (G.discreteDirichletEnergy γ '' {φ : V → ℝ | φ a = 0 ∧ φ b = 1}) :=
  ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact G.discreteDirichletEnergy_nonneg hγ φ⟩

/-- Symmetry $C_{\mathrm{eff}}(a, b) = C_{\mathrm{eff}}(b, a)$ via $\phi \mapsto 1 - \phi$. -/
theorem effectiveConductance_symm [Fintype BEdge] (γ : BEdge → ℝ) (a b : V) : G.effectiveConductance
    γ a b = G.effectiveConductance γ b a := by
  rw [effectiveConductance_def, effectiveConductance_def]
  congr 1; ext E; simp only [mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨φ, ⟨ha, hb⟩, hE⟩ ↦ ⟨fun v ↦ 1 - φ v, ⟨by linarith, by linarith⟩,
    (G.discreteDirichletEnergy_one_sub γ φ).trans hE⟩,
    fun ⟨φ, ⟨hb, ha⟩, hE⟩ ↦ ⟨fun v ↦ 1 - φ v, ⟨by linarith, by linarith⟩,
      (G.discreteDirichletEnergy_one_sub γ φ).trans hE⟩⟩

/-- Symmetry $R_{\mathrm{eff}}(a, b) = R_{\mathrm{eff}}(b, a)$ of `effectiveResistance`. -/
theorem effectiveResistance_symm [Fintype BEdge] (γ : BEdge → ℝ) (a b : V) : G.effectiveResistance γ
    a b = G.effectiveResistance γ b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [G.effectiveResistance_of_ne γ hab, G.effectiveResistance_of_ne γ (Ne.symm hab),
    G.effectiveConductance_symm]

/-- Along any walk `p : G.Walk a b` with $a \ne b$ and $\gamma > 0$,
$(p.\mathrm{resistance}\,\gamma)^{-1} \le C_{\mathrm{eff}}(a, b)$. -/
theorem inv_walk_resistance_le_effectiveConductance [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ
    e) {a b : V} (hab : a ≠ b) (p : G.Walk a b) : (p.resistance γ)⁻¹ ≤ G.effectiveConductance γ a b
    := by
  have hp_pos : 0 < p.resistance γ := p.resistance_pos_of_ne hγ hab
  refine le_csInf ((admPotentials_nonempty hab).image _) fun _ ⟨φ, ⟨ha, hb⟩, hE⟩ ↦ hE ▸ ?_
  have h := p.sq_sub_le_resistance_mul_discreteDirichletEnergy hγ φ
  rw [hb, ha, sub_zero, one_pow] at h; rwa [inv_eq_one_div, div_le_iff₀' hp_pos]

/-- Strict positivity $C_{\mathrm{eff}}(a, b) > 0$ for $a \ne b$ on a walk-preconnected graph. -/
theorem effectiveConductance_pos [Fintype BEdge] (hpre : G.IsPreconnected) {γ : BEdge → ℝ} (hγ : ∀
    e, 0 < γ e) {a b : V} (hab : a ≠ b) : 0 < G.effectiveConductance γ a b := let ⟨p⟩ := hpre a b
    (inv_pos.mpr (p.resistance_pos_of_ne hγ hab)).trans_le
    (G.inv_walk_resistance_le_effectiveConductance hγ hab p)

/-- Coincidence of discrete and continuum variational infima for `effectiveConductance`. -/
theorem effectiveConductance_eq_sInf_continuum [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 ≤ γ e)
    {a b : V} (hab : a ≠ b) : G.effectiveConductance γ a b = sInf (G.continuumDirichletEnergy γ ''
    {u : G.Point → ℝ | G.HasC1EdgeProfiles u ∧ u (.vertex a) = 0 ∧ u (.vertex b) = 1}) := by
  obtain ⟨φ₀, hφ₀a, hφ₀b⟩ := admPotentials_nonempty hab
  have hcont_ne : (G.continuumDirichletEnergy γ '' {u : G.Point → ℝ | G.HasC1EdgeProfiles u ∧ u
    (.vertex a) = 0 ∧ u (.vertex b) = 1}).Nonempty := ⟨_, G.affineExtension φ₀,
    ⟨G.hasC1EdgeProfiles_affineExtension φ₀, hφ₀a, hφ₀b⟩, rfl⟩
  have hcont_bdd : BddBelow (G.continuumDirichletEnergy γ '' {u : G.Point → ℝ | G.HasC1EdgeProfiles
    u ∧ u (.vertex a) = 0 ∧ u (.vertex b) = 1}) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact G.continuumDirichletEnergy_nonneg hγ u⟩
  refine le_antisymm (le_csInf hcont_ne ?_) (le_csInf ((admPotentials_nonempty hab).image _) ?_)
  · rintro _ ⟨u, ⟨huC1, hua, hub⟩, rfl⟩
    obtain ⟨U, hU⟩ := G.hasC1EdgeProfiles_iff.mp huC1
    exact (csInf_le (G.bddBelow_admEnergies hγ a b) ⟨fun v ↦ u (.vertex v), ⟨hua, hub⟩, rfl⟩).trans
      (G.discreteDirichletEnergy_le_continuumDirichletEnergy hγ (fun e ↦ (hU e).1) (fun e ↦ (hU
      e).2))
  · rintro _ ⟨φ, ⟨hφa, hφb⟩, rfl⟩
    rw [← G.continuumDirichletEnergy_affineExtension γ φ]
    exact csInf_le hcont_bdd ⟨G.affineExtension φ, ⟨G.hasC1EdgeProfiles_affineExtension φ, hφa,
      hφb⟩, rfl⟩

/-- Nonnegativity $R_{\mathrm{eff}}(a, b) \ge 0$ of `effectiveResistance` under $\gamma \ge 0$. -/
theorem effectiveResistance_nonneg [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 ≤ γ e) (a b : V) : 0
    ≤ G.effectiveResistance γ a b := by
  by_cases hab : a = b
  · rw [hab, effectiveResistance_self]
  · rw [G.effectiveResistance_of_ne γ hab, inv_nonneg]
    exact le_csInf ((admPotentials_nonempty hab).image _)
      (by rintro _ ⟨φ, _, rfl⟩; exact G.discreteDirichletEnergy_nonneg hγ φ)

/-- Off-diagonal strict positivity $R_{\mathrm{eff}}(a, b) > 0$ for $a \ne b$ when preconnected. -/
theorem effectiveResistance_pos [Fintype BEdge] (hpre : G.IsPreconnected) {γ : BEdge → ℝ} (hγ : ∀ e,
    0 < γ e) {a b : V} (hab : a ≠ b) : 0 < G.effectiveResistance γ a b :=
    G.effectiveResistance_of_ne γ hab ▸ inv_pos.mpr (G.effectiveConductance_pos hpre hγ hab)

/-- Walk resistance upper bound $R_{\mathrm{eff}}(a, b) \le p.\mathrm{resistance}\,\gamma$. -/
theorem effectiveResistance_le_walk_resistance [Fintype BEdge] {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e)
    {a b : V} (p : G.Walk a b) : G.effectiveResistance γ a b ≤ p.resistance γ := by
  by_cases hab : a = b
  · subst hab; rw [effectiveResistance_self]; exact p.resistance_nonneg fun e ↦ (hγ e).le
  · rw [G.effectiveResistance_of_ne γ hab]
    have hle := G.inv_walk_resistance_le_effectiveConductance hγ hab p
    exact (inv_le_comm₀ ((inv_pos.mpr (p.resistance_pos_of_ne hγ hab)).trans_le hle)
      (p.resistance_pos_of_ne hγ hab)).mpr hle

/-- Two-point variational energy inequality $(\phi(b) - \phi(a))^2 \le R_{\mathrm{eff}}(a, b)\,
\mathcal{E}_{\mathrm{disc}}(\phi)$ on a walk-preconnected metric multigraph with $\gamma > 0$. -/
theorem sq_sub_le_effectiveResistance_mul_discreteDirichletEnergy [Fintype BEdge] (hpre :
    G.IsPreconnected) {γ : BEdge → ℝ} (hγ : ∀ e, 0 < γ e) (a b : V) (φ : V → ℝ) : (φ b - φ a) ^ 2 ≤
    G.effectiveResistance γ a b * G.discreteDirichletEnergy γ φ := by
  by_cases hφab : φ b = φ a
  · rw [hφab, sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (G.effectiveResistance_nonneg (fun e ↦ (hγ e).le) a b)
      (G.discreteDirichletEnergy_nonneg (fun e ↦ (hγ e).le) φ)
  · have hab : a ≠ b := fun h ↦ hφab (h ▸ rfl)
    have hsub_ne : φ b - φ a ≠ 0 := sub_ne_zero.mpr hφab
    let φNorm : V → ℝ := fun v ↦ (φ v - φ a) / (φ b - φ a)
    have hE_norm : G.discreteDirichletEnergy γ φNorm =
        G.discreteDirichletEnergy γ φ / (φ b - φ a) ^ 2 := by
      have hlin : φNorm = fun v ↦ (φ b - φ a)⁻¹ * (φ v + (-φ a)) := by ext v; dsimp [φNorm]; ring
      rw [hlin, G.discreteDirichletEnergy_const_mul, G.discreteDirichletEnergy_add_const, inv_pow,
        div_eq_inv_mul]
    have hle : G.effectiveConductance γ a b ≤ G.discreteDirichletEnergy γ φNorm := csInf_le
      (G.bddBelow_admEnergies (fun e ↦ (hγ e).le) a b) ⟨φNorm, ⟨by simp [φNorm], div_self hsub_ne⟩,
      rfl⟩
    rw [hE_norm] at hle
    rw [G.effectiveResistance_of_ne γ hab, inv_mul_eq_div, le_div_iff₀ (G.effectiveConductance_pos
      hpre hγ hab)]
    linarith [(le_div_iff₀ (sq_pos_of_ne_zero hsub_ne)).mp hle]

end EffectiveResistance

/-- Nontrivial positive and negative witnesses on `seriesTwoEdgeGraph 1 1` for
`IsContinuumConductanceHarmonicOn` and `IsDiscreteConductanceHarmonicOn`. -/
theorem exists_conductanceHarmonic_witnesses_nontrivial : ∃ (G : MetricGraph (Fin 3) Bool Empty) (_
    : Nontrivial G.Point) (γ : Bool → ℝ) (uPos uNeg : G.Point → ℝ) (φPos φNeg : Fin 3 → ℝ), (∀ e, 0
    < γ e) ∧ G.IsContinuumConductanceHarmonicOn γ {1} uPos ∧ ¬ G.IsContinuumConductanceHarmonicOn γ
    {1} uNeg ∧ G.IsDiscreteConductanceHarmonicOn γ {1} φPos ∧ ¬ G.IsDiscreteConductanceHarmonicOn γ
    {1} φNeg := by
  let G := seriesTwoEdgeGraph 1 1 zero_lt_one zero_lt_one
  let γ : Bool → ℝ := fun _ ↦ 1
  have hγ : ∀ b, 0 < γ b := fun _ ↦ zero_lt_one
  have hser := seriesTwoEdge_unique_harmonic_and_min_energy 1 1 zero_lt_one zero_lt_one hγ
  let φPos : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
  let φNeg : Fin 3 → ℝ := ![0, 0, 1]
  let uPos : G.Point → ℝ := G.affineExtension φPos
  let uNeg : G.Point → ℝ := G.affineExtension φNeg
  have hφPos_eq : φPos = ![0, (γ true / 1) / (γ false / 1 + γ true / 1), 1] := by
    ext i; fin_cases i <;> norm_num [φPos, γ]
  have huPos : G.IsContinuumConductanceHarmonicOn γ {1} uPos := by
    simpa only [uPos, hφPos_eq] using hser.1
  have hφPos : G.IsDiscreteConductanceHarmonicOn γ {1} φPos :=
    ((G.isContinuumConductanceHarmonicOn_iff_affine_and_discrete hγ {1}
    (G.hasC1EdgeProfiles_affineExtension φPos)).mp huPos).2
  have hφNeg : ¬ G.IsDiscreteConductanceHarmonicOn γ {1} φNeg := fun h ↦ by
    have h1 := (G.isDiscreteConductanceHarmonicOn_iff.mp h) 1 (mem_singleton 1)
    rw [seriesTwoEdge_laplacian_at_one zero_lt_one zero_lt_one γ φNeg] at h1
    change (1 / 1 : ℝ) * (1 - 0) + (1 / 1) * (0 - 0) = 0 at h1; norm_num at h1
  have huNeg : ¬ G.IsContinuumConductanceHarmonicOn γ {1} uNeg := fun h ↦ hφNeg
    (((G.isContinuumConductanceHarmonicOn_iff_affine_and_discrete hγ {1}
    (G.hasC1EdgeProfiles_affineExtension φNeg)).mp h).2)
  exact ⟨G, inferInstance, γ, uPos, uNeg, φPos, φNeg, hγ, huPos, huNeg, hφPos, hφNeg⟩

end MetricGraph
