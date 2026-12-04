module

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape

/-!
# Simplicial Persistence Diagrams and Lower-Star Weights

This module constructs lower-star vertex-maximum simplex weights `vertexMaxWeight` and degree-$k$
and total finite persistence diagrams of face-monotone weight filtrations on finite abstract
simplicial precomplexes (`PreAbstractSimplicialComplex`), together with persistent Betti birth and
bar multiplicities, antitone death-index bounds, birth-death pairing properties, and empty-diagram
characterizations for complexes with at most one face.

## Main declarations

- `PreAbstractSimplicialComplex.vertexMaxWeight`,
  `PreAbstractSimplicialComplex.isFaceMonotone_vertexMaxWeight`,
  `PreAbstractSimplicialComplex.abs_vertexMaxWeight_sub_le`: lower-star vertex-maximum simplex
  weight, face monotonicity, and supremum-norm stability.
- `PreAbstractSimplicialComplex.critValues`, `PreAbstractSimplicialComplex.critThreshold`,
  `PreAbstractSimplicialComplex.cumBetti`, `PreAbstractSimplicialComplex.birthMult`,
  `PreAbstractSimplicialComplex.barMultiplicity`, `PreAbstractSimplicialComplex.DiagramIndex`,
  `PreAbstractSimplicialComplex.persistenceDiagram`,
  `PreAbstractSimplicialComplex.persistenceDiagramClass`,
  `PreAbstractSimplicialComplex.maxFaceCard`,
  `PreAbstractSimplicialComplex.totalPersistenceDiagram`,
  `PreAbstractSimplicialComplex.totalPersistenceDiagramClass`: finite persistence diagram
  constructions and definitional API.
- `PreAbstractSimplicialComplex.birthMult_antitone_right`,
  `PreAbstractSimplicialComplex.isBirthDeathPair_persistenceDiagram`,
  `PreAbstractSimplicialComplex.persistenceDiagram_isEmpty_of_card_le_one`,
  `PreAbstractSimplicialComplex.isBirthDeathPair_totalPersistenceDiagram`: multiplicity
  monotonicity, lifespan positivity, and vanishing for trivial complexes.
-/

public section

open CategoryTheory AlgebraicTopology

universe u

namespace PreAbstractSimplicialComplex

/-! ### Lower-star vertex-maximum simplex weights -/

section VertexMaxWeight

variable {V : Type u}

/-- Lower-star (vertex-maximum) simplex weight $w_f(\sigma) = \max_{x \in \sigma} f(x)$ of a
vertex function $f : V \to \mathbb{R}$, taking value $0$ on the empty finset. -/
def vertexMaxWeight (f : V → ℝ) (σ : Finset V) : ℝ :=
  if hσ : σ.Nonempty then σ.sup' hσ f else 0

/-- Definitional unfolding of `vertexMaxWeight`. -/
lemma vertexMaxWeight_def (f : V → ℝ) (σ : Finset V) :
    vertexMaxWeight f σ = if hσ : σ.Nonempty then σ.sup' hσ f else 0 := by rfl

/-- Evaluation of `vertexMaxWeight` on a nonempty finset. -/
@[simp, grind =]
lemma vertexMaxWeight_of_nonempty (f : V → ℝ) {σ : Finset V} (hσ : σ.Nonempty) :
    vertexMaxWeight f σ = σ.sup' hσ f := dite_eq_left hσ

/-- Evaluation of `vertexMaxWeight` on a singleton `{v}`. -/
@[grind =]
lemma vertexMaxWeight_singleton (f : V → ℝ) (v : V) :
    vertexMaxWeight f {v} = f v := by simp

/-- `vertexMaxWeight f` is face-monotone on every abstract simplicial precomplex `K`. -/
theorem isFaceMonotone_vertexMaxWeight (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    K.IsFaceMonotone (vertexMaxWeight f) := by
  intro σ τ hσ hτ hτσ
  have hσne : σ.Nonempty := hτ.mono hτσ
  rw [vertexMaxWeight_of_nonempty f hτ, vertexMaxWeight_of_nonempty f hσne, Finset.sup'_le_iff]
  intro x hx
  exact Finset.le_sup' f (hτσ hx)

/-- Pointwise stability of `vertexMaxWeight` on a simplex `σ` from vertex bounds on `σ`. -/
theorem abs_vertexMaxWeight_sub_le_of_forall_mem (f g : V → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {σ : Finset V} (hfg : ∀ x ∈ σ, |f x - g x| ≤ ε) :
    |vertexMaxWeight f σ - vertexMaxWeight g σ| ≤ ε := by
  by_cases hσ : σ.Nonempty
  · rw [vertexMaxWeight_of_nonempty f hσ, vertexMaxWeight_of_nonempty g hσ, abs_sub_le_iff]
    constructor
    · suffices h : σ.sup' hσ f ≤ σ.sup' hσ g + ε by linarith
      rw [Finset.sup'_le_iff]
      intro x hx
      linarith [(le_abs_self (f x - g x)).trans (hfg x hx), Finset.le_sup' g hx]
    · suffices h : σ.sup' hσ g ≤ σ.sup' hσ f + ε by linarith
      rw [Finset.sup'_le_iff]
      intro x hx
      linarith [(le_abs_self (g x - f x)).trans (abs_sub_comm (f x) (g x) ▸ hfg x hx),
        Finset.le_sup' f hx]
  · simp [vertexMaxWeight_def, hσ, hε]

/-- Global supremum-bound stability of `vertexMaxWeight`: if $|f(x) - g(x)| \le \varepsilon$ for
all $x \in V$, then $|w_f(\sigma) - w_g(\sigma)| \le \varepsilon$ for all $\sigma$. -/
theorem abs_vertexMaxWeight_sub_le (f g : V → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ x : V, |f x - g x| ≤ ε) (σ : Finset V) :
    |vertexMaxWeight f σ - vertexMaxWeight g σ| ≤ ε :=
  abs_vertexMaxWeight_sub_le_of_forall_mem f g hε fun x _ ↦ hfg x

end VertexMaxWeight

/-! ### Finite persistence diagrams and persistent Betti multiplicities -/

section PersistenceDiagram

variable {V : Type u}

/-- Finite set of critical filtration values $w(K.\mathrm{faces}) \subseteq \mathbb{R}$ of a
finite simplicial precomplex `K`. -/
noncomputable def critValues (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) : Finset ℝ :=
  hfin.toFinset.image w

/-- Definitional unfolding of `critValues`. -/
lemma critValues_def (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) :
    critValues K hfin w = hfin.toFinset.image w := by rfl

/-- Membership characterization for `critValues`. -/
@[simp, grind =]
lemma mem_critValues_iff {K : PreAbstractSimplicialComplex V} {hfin : K.faces.Finite}
    {w : Finset V → ℝ} {t : ℝ} :
    t ∈ critValues K hfin w ↔ ∃ σ ∈ K, w σ = t := by
  rw [critValues_def, Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hfin.mem_toFinset.mp hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hfin.mem_toFinset.mpr hσ, rfl⟩

/-- Strictly increasing order embedding enumerating `critValues K hfin w`. -/
noncomputable def critThreshold (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) : Fin (critValues K hfin w).card ↪o ℝ :=
  (critValues K hfin w).orderEmbOfFin rfl

/-- Definitional unfolding of `critThreshold`. -/
lemma critThreshold_def (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) :
    critThreshold K hfin w = (critValues K hfin w).orderEmbOfFin rfl := by rfl

/-- `critThreshold K hfin w` is strictly monotone. -/
lemma strictMono_critThreshold (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) : StrictMono (critThreshold K hfin w) :=
  (critThreshold K hfin w).strictMono

/-- Range of `critThreshold K hfin w` equals `(critValues K hfin w : Set ℝ)`. -/
lemma range_critThreshold (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) :
    Set.range (critThreshold K hfin w) = (critValues K hfin w : Set ℝ) :=
  Finset.range_orderEmbOfFin _ _

/-- Every critical threshold `critThreshold K hfin w r` belongs to `critValues K hfin w`. -/
lemma critThreshold_mem_critValues (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) (r : Fin (critValues K hfin w).card) :
    critThreshold K hfin w r ∈ critValues K hfin w := by
  rw [critThreshold_def]
  exact Finset.orderEmbOfFin_mem (critValues K hfin w) rfl r

/-- Every face $\sigma \in K$ has weight $w(\sigma)$ in the range of `critThreshold`. -/
lemma exists_critThreshold_eq_of_mem (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) {σ : Finset V} (hσ : σ ∈ K) :
    ∃ r : Fin (critValues K hfin w).card, critThreshold K hfin w r = w σ := by
  have hwmem : w σ ∈ (critValues K hfin w : Set ℝ) :=
    Finset.mem_coe.mpr (mem_critValues_iff.mpr ⟨σ, hσ, rfl⟩)
  rw [← range_critThreshold] at hwmem
  exact hwmem

/-- Every critical threshold `critThreshold K hfin w r` is realized by some face $\sigma \in K$. -/
lemma exists_mem_critThreshold_eq (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite)
    (w : Finset V → ℝ) (r : Fin (critValues K hfin w).card) :
    ∃ σ ∈ K, w σ = critThreshold K hfin w r :=
  mem_critValues_iff.mp (critThreshold_mem_critValues K hfin w r)

/-- Cumulative persistent Betti number $\beta_k^{t_r, t_s}(K, w)$ at critical indices $r \le s$. -/
noncomputable def cumBetti (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) (r s : Fin (critValues K hfin w).card) : ℕ :=
  if hrs : r ≤ s then
    K.persistentSimplicialBetti hw k ((strictMono_critThreshold K hfin w).monotone hrs)
  else 0

/-- Definitional unfolding of `cumBetti`. -/
lemma cumBetti_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) (r s : Fin (critValues K hfin w).card) :
    cumBetti K hw hfin k r s =
      if hrs : r ≤ s then
        K.persistentSimplicialBetti hw k ((strictMono_critThreshold K hfin w).monotone hrs)
      else 0 := by rfl

/-- Evaluation of `cumBetti` when `r ≤ s`. -/
lemma cumBetti_of_le (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) {r s : Fin (critValues K hfin w).card} (hrs : r ≤ s) :
    cumBetti K hw hfin k r s =
      K.persistentSimplicialBetti hw k ((strictMono_critThreshold K hfin w).monotone hrs) := by
  rw [cumBetti_def, dite_eq_left hrs]

/-- Number of degree-$k$ homology classes born at critical threshold $t_r$ and still alive at $t_s$
($r \le s$). -/
noncomputable def birthMult (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) (r s : Fin (critValues K hfin w).card) : ℕ :=
  if hr : 0 < r.1 then
    cumBetti K hw hfin k r s - cumBetti K hw hfin k ⟨r.1 - 1, by omega⟩ s
  else
    cumBetti K hw hfin k r s

/-- Definitional unfolding of `birthMult`. -/
lemma birthMult_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) (r s : Fin (critValues K hfin w).card) :
    birthMult K hw hfin k r s =
      if hr : 0 < r.1 then
        cumBetti K hw hfin k r s - cumBetti K hw hfin k ⟨r.1 - 1, by omega⟩ s
      else
        cumBetti K hw hfin k r s := by rfl

/-- Evaluation of `birthMult` when `0 < r.1`. -/
lemma birthMult_of_pos (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) {r s : Fin (critValues K hfin w).card} (hr : 0 < r.1) :
    birthMult K hw hfin k r s =
      cumBetti K hw hfin k r s - cumBetti K hw hfin k ⟨r.1 - 1, by omega⟩ s := by
  rw [birthMult_def, dite_eq_left hr]

/-- Evaluation of `birthMult` when `r.1 = 0`. -/
lemma birthMult_zero (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) {r s : Fin (critValues K hfin w).card} (hr : r.1 = 0) :
    birthMult K hw hfin k r s = cumBetti K hw hfin k r s := by
  rw [birthMult_def, dite_eq_right (by omega)]

private lemma finrank_sub_finrank_antitone_of_surj {R M₁ M₂ : Type*} [DivisionRing R]
    [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    {A₀ A₁ : Submodule R M₁} (hA : A₀ ≤ A₁)
    {B₀ B₁ : Submodule R M₂} (hB : B₀ ≤ B₁)
    (f : M₁ →ₗ[R] M₂) (hf₁ : A₁.map f = B₁) (hf₀ : A₀.map f = B₀) :
    Module.finrank R B₁ - Module.finrank R B₀ ≤ Module.finrank R A₁ - Module.finrank R A₀ := by
  let U := A₀.comap A₁.subtype
  let W := B₀.comap B₁.subtype
  have hU_map : U.map A₁.subtype = A₀ := by
    ext x
    simp only [U, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hw0, hwx⟩ ↦ hwx ▸ hw0, fun hx0 ↦ ⟨x, hA hx0, hx0, rfl⟩⟩
  have hW_map : W.map B₁.subtype = B₀ := by
    ext x
    simp only [W, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hw0, hwx⟩ ↦ hwx ▸ hw0, fun hx0 ↦ ⟨x, hB hx0, hx0, rfl⟩⟩
  have hU_fin : Module.finrank R U = Module.finrank R A₀ :=
    hU_map ▸ (Submodule.equivMapOfInjective A₁.subtype A₁.injective_subtype U).finrank_eq
  have hW_fin : Module.finrank R W = Module.finrank R B₀ :=
    hW_map ▸ (Submodule.equivMapOfInjective B₁.subtype B₁.injective_subtype W).finrank_eq
  have hU_dim : Module.finrank R (A₁ ⧸ U) + Module.finrank R A₀ = Module.finrank R A₁ := by
    rw [← hU_fin]; exact Submodule.finrank_quotient_add_finrank U
  have hW_dim : Module.finrank R (B₁ ⧸ W) + Module.finrank R B₀ = Module.finrank R B₁ := by
    rw [← hW_fin]; exact Submodule.finrank_quotient_add_finrank W
  have hmaps : ∀ x ∈ A₁, f x ∈ B₁ := by
    intro x hx; rw [← hf₁]; exact Submodule.mem_map_of_mem hx
  let g : A₁ →ₗ[R] B₁ := f.restrict hmaps
  have hg_ker : U ≤ LinearMap.ker (W.mkQ.comp g) := by
    intro ⟨x, hx1⟩ hx0
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change f x ∈ B₀
    rw [← hf₀]
    exact Submodule.mem_map_of_mem hx0
  let q : (A₁ ⧸ U) →ₗ[R] (B₁ ⧸ W) := Submodule.liftQ U (W.mkQ.comp g) hg_ker
  have hq_surj : Function.Surjective q := by
    rintro ⟨y, hy1⟩
    rw [← hf₁, Submodule.mem_map] at hy1
    rcases hy1 with ⟨x, hx1, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨x, hx1⟩, rfl⟩
  have hfin_le := LinearMap.finrank_le_finrank_of_surjective hq_surj
  omega

/-- Death-index antitone property of `birthMult`: for $r \le s_1 \le s_2$,
$\mathrm{birthMult}(r, s_2) \le \mathrm{birthMult}(r, s_1)$. -/
theorem birthMult_antitone_right (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) {r s₁ s₂ : Fin (critValues K hfin w).card} (hrs : r ≤ s₁) (hs : s₁ ≤ s₂) :
    birthMult K hw hfin k r s₂ ≤ birthMult K hw hfin k r s₁ := by
  let t := critThreshold K hfin w
  have ht : Monotone t := (strictMono_critThreshold K hfin w).monotone
  have hfin₁ : FiniteDimensional (ZMod 2) ((K.persistentHomologyDiagram hw k).obj (t s₁)) := by
    rw [persistentHomologyDiagram_obj]
    exact finiteDimensional_zmodTwoHomology_of_finite (finite_faces_weightSublevel hfin hw (t s₁)) k
  have hfin₂ : FiniteDimensional (ZMod 2) ((K.persistentHomologyDiagram hw k).obj (t s₂)) := by
    rw [persistentHomologyDiagram_obj]
    exact finiteDimensional_zmodTwoHomology_of_finite (finite_faces_weightSublevel hfin hw (t s₂)) k
  let f : ((K.persistentHomologyDiagram hw k).obj (t s₁)) →ₗ[ZMod 2]
      ((K.persistentHomologyDiagram hw k).obj (t s₂)) :=
    ((K.persistentHomologyDiagram hw k).map (homOfLE (ht hs))).hom
  have hf₁ : (K.persistentHomologySubmodule hw k (ht hrs)).map f =
      K.persistentHomologySubmodule hw k (ht (hrs.trans hs)) :=
    K.map_persistentHomologySubmodule hw k (ht hrs) (ht hs)
  rw [birthMult_def, birthMult_def]
  split_ifs with hr
  · let r' : Fin (critValues K hfin w).card := ⟨r.1 - 1, by omega⟩
    have hr'r : r' ≤ r := Fin.le_def.mpr (by simp [r'])
    have hf₀ : (K.persistentHomologySubmodule hw k (ht (hr'r.trans hrs))).map f =
        K.persistentHomologySubmodule hw k (ht ((hr'r.trans hrs).trans hs)) :=
      K.map_persistentHomologySubmodule hw k (ht (hr'r.trans hrs)) (ht hs)
    have hA : K.persistentHomologySubmodule hw k (ht (hr'r.trans hrs)) ≤
        K.persistentHomologySubmodule hw k (ht hrs) :=
      CategoryTheory.persistentSubmodule_mono_left (K.persistentHomologyDiagram hw k)
        (ht hr'r) (ht hrs)
    have hB : K.persistentHomologySubmodule hw k (ht ((hr'r.trans hrs).trans hs)) ≤
        K.persistentHomologySubmodule hw k (ht (hrs.trans hs)) :=
      CategoryTheory.persistentSubmodule_mono_left (K.persistentHomologyDiagram hw k)
        (ht hr'r) (ht (hrs.trans hs))
    have hc1 : cumBetti K hw hfin k r s₁ =
        Module.finrank (ZMod 2) (K.persistentHomologySubmodule hw k (ht hrs)) := by
      rw [cumBetti_of_le K hw hfin k hrs, persistentSimplicialBetti_def,
        CategoryTheory.persistentBetti_def]; rfl
    have hc2 : cumBetti K hw hfin k r' s₁ =
        Module.finrank (ZMod 2) (K.persistentHomologySubmodule hw k (ht (hr'r.trans hrs))) := by
      rw [cumBetti_of_le K hw hfin k (hr'r.trans hrs), persistentSimplicialBetti_def,
        CategoryTheory.persistentBetti_def]; rfl
    have hc3 : cumBetti K hw hfin k r s₂ =
        Module.finrank (ZMod 2) (K.persistentHomologySubmodule hw k (ht (hrs.trans hs))) := by
      rw [cumBetti_of_le K hw hfin k (hrs.trans hs), persistentSimplicialBetti_def,
        CategoryTheory.persistentBetti_def]; rfl
    have hc4 : cumBetti K hw hfin k r' s₂ =
        Module.finrank (ZMod 2)
          (K.persistentHomologySubmodule hw k (ht ((hr'r.trans hrs).trans hs))) := by
      rw [cumBetti_of_le K hw hfin k ((hr'r.trans hrs).trans hs), persistentSimplicialBetti_def,
        CategoryTheory.persistentBetti_def]; rfl
    rw [hc1, hc2, hc3, hc4]
    exact finrank_sub_finrank_antitone_of_surj hA hB f hf₁ hf₀
  · rw [cumBetti_of_le K hw hfin k (hrs.trans hs), cumBetti_of_le K hw hfin k hrs]
    exact K.persistentSimplicialBetti_mono_right hfin hw k (ht hrs) (ht hs)

/-- Multiplicity $\mu_k(r, s)$ of the finite persistence interval $(t_r, t_s)$ ($r < s$) in
degree-$k$ persistent homology of `(K, w)`. -/
noncomputable def barMultiplicity (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) (r s : Fin (critValues K hfin w).card) : ℕ :=
  if hrs : r < s then
    birthMult K hw hfin k r ⟨s.1 - 1, by omega⟩ - birthMult K hw hfin k r s
  else 0

/-- Definitional unfolding of `barMultiplicity`. -/
lemma barMultiplicity_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) (r s : Fin (critValues K hfin w).card) :
    barMultiplicity K hw hfin k r s =
      if hrs : r < s then
        birthMult K hw hfin k r ⟨s.1 - 1, by omega⟩ - birthMult K hw hfin k r s
      else 0 := by rfl

/-- Evaluation of `barMultiplicity` when `r < s`. -/
lemma barMultiplicity_of_lt (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (k : ℕ) {r s : Fin (critValues K hfin w).card} (hrs : r < s) :
    barMultiplicity K hw hfin k r s =
      birthMult K hw hfin k r ⟨s.1 - 1, by omega⟩ - birthMult K hw hfin k r s := by
  rw [barMultiplicity_def, dite_eq_left hrs]

/-- Index type of finite persistence intervals in degree $k$ for `(K, w)`. -/
abbrev DiagramIndex (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ) : Type :=
  Σ p : {p : Fin (critValues K hfin w).card × Fin (critValues K hfin w).card // p.1 < p.2},
    Fin (barMultiplicity K hw hfin k p.1.1 p.1.2)

/-- Degree-$k$ finite persistence diagram $\mathcal{D}_k(K, w)$ of a finite filtered simplicial
precomplex `(K, w)`, listing each finite birth-death pair $(t_r, t_s)$ ($r < s$) with
multiplicity $\mu_k(r, s)$. -/
noncomputable def persistenceDiagram (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ) :
    DiagramIndex K hw hfin k → ℝ × ℝ :=
  fun idx ↦ (critThreshold K hfin w idx.1.1.1, critThreshold K hfin w idx.1.1.2)

/-- Definitional unfolding of `persistenceDiagram`. -/
lemma persistenceDiagram_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ) :
    K.persistenceDiagram hw hfin k =
      fun idx ↦ (critThreshold K hfin w idx.1.1.1, critThreshold K hfin w idx.1.1.2) := by rfl

/-- Evaluation of `persistenceDiagram` on an interval index `idx`. -/
@[simp, grind =]
lemma persistenceDiagram_apply (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ)
    (idx : DiagramIndex K hw hfin k) :
    K.persistenceDiagram hw hfin k idx =
      (critThreshold K hfin w idx.1.1.1, critThreshold K hfin w idx.1.1.2) := by rfl

/-- Quotient class $[\mathcal{D}_k(K, w)] \in \mathcal{D}_\infty$ in `DiagramSpace`. -/
noncomputable def persistenceDiagramClass (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ) :
    DiagramSpace :=
  DiagramSpace.ofFamily (K.persistenceDiagram hw hfin k)

/-- Definitional unfolding of `persistenceDiagramClass`. -/
lemma persistenceDiagramClass_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ) :
    K.persistenceDiagramClass hw hfin k =
      DiagramSpace.ofFamily (K.persistenceDiagram hw hfin k) := by rfl

/-- Every point $(b, d)$ in `K.persistenceDiagram hw hfin k` satisfies $b < d$. -/
theorem birth_lt_death_persistenceDiagram (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ)
    (idx : DiagramIndex K hw hfin k) :
    (K.persistenceDiagram hw hfin k idx).1 < (K.persistenceDiagram hw hfin k idx).2 :=
  strictMono_critThreshold K hfin w idx.1.2

/-- Every point in `K.persistenceDiagram hw hfin k` is a birth-death pair. -/
theorem isBirthDeathPair_persistenceDiagram (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) (k : ℕ)
    (idx : DiagramIndex K hw hfin k) :
    IsBirthDeathPair (K.persistenceDiagram hw hfin k idx) :=
  (K.birth_lt_death_persistenceDiagram hw hfin k idx).le

/-- Any finite simplicial precomplex with at most one face has an empty persistence diagram in every
homological degree `k`. -/
theorem persistenceDiagram_isEmpty_of_card_le_one {K : PreAbstractSimplicialComplex V}
    (hfin : K.faces.Finite) (hcard : hfin.toFinset.card ≤ 1)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (k : ℕ) :
    IsEmpty (DiagramIndex K hw hfin k) := by
  refine ⟨fun idx ↦ ?_⟩
  have hm : (critValues K hfin w).card ≤ 1 :=
    (Finset.card_image_le).trans hcard
  have hlt := idx.1.2
  have h1 := idx.1.1.1.2
  have h2 := idx.1.1.2.2
  have hlt' : idx.1.1.1.1 < idx.1.1.2.1 := hlt
  omega

/-- Upper bound on the vertex cardinality of faces in a finite simplicial precomplex. -/
noncomputable def maxFaceCard (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite) : ℕ :=
  if h : hfin.toFinset.Nonempty then hfin.toFinset.sup' h Finset.card else 0

/-- Definitional unfolding of `maxFaceCard`. -/
lemma maxFaceCard_def (K : PreAbstractSimplicialComplex V) (hfin : K.faces.Finite) :
    K.maxFaceCard hfin =
      if h : hfin.toFinset.Nonempty then hfin.toFinset.sup' h Finset.card else 0 := by rfl

/-- Total finite persistence diagram $\mathcal{D}(K, w) = \bigsqcup_{k < \mathrm{maxFaceCard}(K)}
\mathcal{D}_k(K, w)$ across all homological degrees of `K`. -/
noncomputable def totalPersistenceDiagram (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) :
    (Σ k : Fin (maxFaceCard K hfin), DiagramIndex K hw hfin k.1) → ℝ × ℝ :=
  fun idx ↦ K.persistenceDiagram hw hfin idx.1.1 idx.2

/-- Definitional unfolding of `totalPersistenceDiagram`. -/
lemma totalPersistenceDiagram_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) :
    K.totalPersistenceDiagram hw hfin =
      fun idx ↦ K.persistenceDiagram hw hfin idx.1.1 idx.2 := by rfl

/-- Evaluation of `totalPersistenceDiagram` on a degree-indexed interval. -/
@[simp, grind =]
lemma totalPersistenceDiagram_apply (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (idx : Σ k : Fin (maxFaceCard K hfin), DiagramIndex K hw hfin k.1) :
    K.totalPersistenceDiagram hw hfin idx =
      K.persistenceDiagram hw hfin idx.1.1 idx.2 := by rfl

/-- Quotient class $[\mathcal{D}(K, w)] \in \mathcal{D}_\infty$ of the total persistence diagram. -/
noncomputable def totalPersistenceDiagramClass (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) :
    DiagramSpace :=
  DiagramSpace.ofFamily (K.totalPersistenceDiagram hw hfin)

/-- Definitional unfolding of `totalPersistenceDiagramClass`. -/
lemma totalPersistenceDiagramClass_def (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite) :
    K.totalPersistenceDiagramClass hw hfin =
      DiagramSpace.ofFamily (K.totalPersistenceDiagram hw hfin) := by rfl

/-- Every point in `K.totalPersistenceDiagram hw hfin` has $b < d$. -/
theorem birth_lt_death_totalPersistenceDiagram (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (idx : Σ k : Fin (maxFaceCard K hfin), DiagramIndex K hw hfin k.1) :
    (K.totalPersistenceDiagram hw hfin idx).1 < (K.totalPersistenceDiagram hw hfin idx).2 :=
  K.birth_lt_death_persistenceDiagram hw hfin idx.1.1 idx.2

/-- Every point in `K.totalPersistenceDiagram hw hfin` is a birth-death pair. -/
theorem isBirthDeathPair_totalPersistenceDiagram (K : PreAbstractSimplicialComplex V)
    {w : Finset V → ℝ} (hw : K.IsFaceMonotone w) (hfin : K.faces.Finite)
    (idx : Σ k : Fin (maxFaceCard K hfin), DiagramIndex K hw hfin k.1) :
    IsBirthDeathPair (K.totalPersistenceDiagram hw hfin idx) :=
  (K.birth_lt_death_totalPersistenceDiagram hw hfin idx).le

end PersistenceDiagram

end PreAbstractSimplicialComplex

end
