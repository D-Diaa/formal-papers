module

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.Dynamics.RationalParameterTeichmuller.ParameterSpace.Moduli

/-!
# Coordinatewise Product Maps, Diagonal Relations, and Rational Product Dynamics

This module develops coordinatewise product self-maps `Dynamics.prodEval` and fiber powers
`Dynamics.fiberPowerEval` on arbitrary function spaces $\iota \to V$, characterizes their
preperiodic loci `Dynamics.singlePreperiodicSet` over finite index types, establishes diagonal
periodicity and preperiodicity criteria for pair evaluations `Dynamics.pairEval` on $V \times V$,
proves the pigeonhole compositional-relation engine (`Dynamics.pigeonholeSeq`,
`Dynamics.comp_rel_right_mul`, `Dynamics.exists_common_comp_rel`,
`Dynamics.exists_comp_rel_of_tag_relation`), specializes these results to coordinatewise tuples of
rational maps `Dynamics.RatMap.prodEval` on $(\mathbb{P}^1(K))^\iota$ (including surjectivity of
`Dynamics.RatMap.evalP1` over algebraically closed fields), and provides `[Nontrivial]` positive
and negative witnesses over $\mathbb{Q}$.

## Main declarations
- `Dynamics.prodEval`, `Dynamics.prodEval_iterate`,
  `Dynamics.mem_singlePreperiodicSet_prodEval_iff`, `Dynamics.singlePreperiodicSet_prodEval`,
  `Dynamics.mapsTo_proj_singlePreperiodicSet_prodEval`,
  `Dynamics.singlePreperiodicSet_prodEval_iterate`: coordinatewise product self-maps, preperiodic
  product loci, coordinate projections, and positive-iterate invariance.
- `Dynamics.fiberPowerEval`, `Dynamics.fiberPowerEval_iterate`,
  `Dynamics.singlePreperiodicSet_fiberPowerEval`: $m$-th fiber powers and their preperiodic loci.
- `Dynamics.diagSet`, `Dynamics.pairEval`, `Dynamics.pairEval_iterate`,
  `Dynamics.diagSet_periodic_iff_iterate_eq`, `Dynamics.diagSet_preperiodic_of_comp_rel`:
  diagonal periodicity and preperiodicity characterizations for pair maps.
- `Dynamics.comp_rel_right_mul`, `Dynamics.comp_rel_mul`, `Dynamics.exists_common_comp_rel`,
  `Dynamics.pigeonholeSeq`, `Dynamics.pigeonhole_comp_rel_step`,
  `Dynamics.exists_comp_rel_of_tag_relation`: multiplicative closure of one-sided compositional
  relations and the pigeonhole extraction engine.
- `Dynamics.RatMap.prodEval`, `Dynamics.RatMap.singlePreperiodicSet_prodEval`,
  `Dynamics.RatMap.surjective_evalP1`, `Dynamics.RatMap.diagSet_periodic_iff`,
  `Dynamics.RatMap.diagSet_preperiodic_of_comp_rel`: specialization to rational maps on
  $\mathbb{P}^1(K)$.
- `Dynamics.mem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne`,
  `Dynamics.notMem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne_zero`,
  `Dynamics.diagSet_periodic_neg_id_two`, `Dynamics.diagSet_not_periodic_neg_id_one`: concrete
  `[Nontrivial]` witnesses over $\mathbb{Q}$.
-/

@[expose] public section

namespace Dynamics

section ProductSelfMaps

open Function

variable {ι κ V : Type*}

/-- Coordinatewise product self-map $(f_i)_{i \in \iota}$ acting on $\iota \to V$ by
$x \mapsto (i \mapsto f_i(x_i))$. -/
def prodEval (f : ι → (V → V)) (x : ι → V) : ι → V := fun i ↦ f i (x i)

/-- Definitional equality for `Dynamics.prodEval`. -/
lemma prodEval_def (f : ι → (V → V)) (x : ι → V) : prodEval f x = fun i ↦ f i (x i) := rfl

/-- Coordinatewise evaluation of `Dynamics.prodEval`. -/
@[simp, grind =] lemma prodEval_apply (f : ι → (V → V)) (x : ι → V) (i : ι) :
    prodEval f x i = f i (x i) := rfl

/-- Evaluating the coordinatewise identity family fixes every point $x : \iota \to V$. -/
@[simp] lemma prodEval_id (x : ι → V) : prodEval (fun _ : ι ↦ (id : V → V)) x = x := rfl

/-- Coordinatewise composition of families corresponds to composition of `Dynamics.prodEval`. -/
lemma prodEval_comp (g f : ι → (V → V)) (x : ι → V) :
    prodEval (fun i ↦ g i ∘ f i) x = prodEval g (prodEval f x) := rfl

/-- The $n$-th iterate of `Dynamics.prodEval f` evaluates coordinatewise as the $n$-th iterate of
each factor $f_i$. -/
@[simp, grind =] theorem prodEval_iterate (f : ι → (V → V)) (n : ℕ) (x : ι → V) (i : ι) :
    (prodEval f)^[n] x i = (f i)^[n] (x i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', prodEval_apply, ih]

/-- For a finite index type $\iota$, a point $x : \iota \to V$ is preperiodic under
`Dynamics.prodEval f` if and only if each coordinate $x_i$ is preperiodic under $f_i$. -/
theorem mem_singlePreperiodicSet_prodEval_iff [Finite ι] (f : ι → (V → V)) (x : ι → V) :
    x ∈ singlePreperiodicSet (prodEval f) ↔ ∀ i : ι, x i ∈ singlePreperiodicSet (f i) := by
  constructor
  · rintro ⟨m, n, hmn, hEq⟩ i
    exact ⟨m, n, hmn, by simpa only [prodEval_iterate] using congrFun hEq i⟩
  · intro hx
    rw [mem_singlePreperiodicSet_iff_finite_range]
    have hfin : ∀ i : ι, (Set.range (fun k : ℕ ↦ (f i)^[k] (x i))).Finite :=
      fun i ↦ (mem_singlePreperiodicSet_iff_finite_range (f i) (x i)).mp (hx i)
    refine (Set.Finite.pi' hfin).subset ?_
    rintro _ ⟨k, rfl⟩ i
    exact ⟨k, (prodEval_iterate f k x i).symm⟩

/-- Over a finite index type $\iota$, the preperiodic locus of `Dynamics.prodEval f` is the
Cartesian product `Set.univ.pi (fun i ↦ singlePreperiodicSet (f i))`. -/
theorem singlePreperiodicSet_prodEval [Finite ι] (f : ι → (V → V)) :
    singlePreperiodicSet (prodEval f) = Set.univ.pi (fun i ↦ singlePreperiodicSet (f i)) := by
  ext x
  rw [mem_singlePreperiodicSet_prodEval_iff]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Pulling back coordinates along any index map $\sigma : \kappa \to \iota$ maps the preperiodic
locus of `Dynamics.prodEval f` into that of `Dynamics.prodEval (f ∘ σ)`. -/
theorem mapsTo_comp_singlePreperiodicSet_prodEval (σ : κ → ι) (f : ι → (V → V)) :
    Set.MapsTo (fun (x : ι → V) (k : κ) ↦ x (σ k))
      (singlePreperiodicSet (prodEval f))
      (singlePreperiodicSet (prodEval (fun k ↦ f (σ k)))) := by
  rintro x ⟨m, n, hmn, hEq⟩
  exact ⟨m, n, hmn, funext fun k ↦ by simpa only [prodEval_iterate] using congrFun hEq (σ k)⟩

/-- Restricting coordinates to a subset $J \subseteq \iota$ maps the preperiodic locus of
`Dynamics.prodEval f` into that of the restricted product map. -/
theorem mapsTo_proj_singlePreperiodicSet_prodEval (J : Set ι) (f : ι → (V → V)) :
    Set.MapsTo (fun (x : ι → V) (j : J) ↦ x j.1)
      (singlePreperiodicSet (prodEval f))
      (singlePreperiodicSet (prodEval (fun j : J ↦ f j.1))) :=
  mapsTo_comp_singlePreperiodicSet_prodEval Subtype.val f

/-- Over a finite index type $\iota$, replacing each coordinate map $f_i$ by a positive iterate
$f_i^{[a_i]}$ ($a_i > 0$) preserves the preperiodic locus of `Dynamics.prodEval`. -/
theorem singlePreperiodicSet_prodEval_iterate [Finite ι] (f : ι → (V → V)) (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) :
    singlePreperiodicSet (prodEval (fun i ↦ (f i)^[a i])) =
      singlePreperiodicSet (prodEval f) := by
  rw [singlePreperiodicSet_prodEval, singlePreperiodicSet_prodEval]
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  exact forall_congr' fun i ↦ by rw [singlePreperiodicSet_iterate (f i) (ha i)]

/-- The $m$-th fiber power of a coordinatewise product self-map $f : \iota \to (V \to V)$, acting
on $\mathrm{Fin}\, m \to \iota \to V$ by applying `Dynamics.prodEval f` in each fiber coordinate. -/
def fiberPowerEval (f : ι → (V → V)) (m : ℕ) (x : Fin m → ι → V) : Fin m → ι → V :=
  fun k ↦ prodEval f (x k)

/-- Definitional equality for `Dynamics.fiberPowerEval`. -/
lemma fiberPowerEval_def (f : ι → (V → V)) (m : ℕ) (x : Fin m → ι → V) :
    fiberPowerEval f m x = fun k ↦ prodEval f (x k) := rfl

/-- `Dynamics.fiberPowerEval f m` coincides with `Dynamics.prodEval` of the constant family
`fun _ : Fin m ↦ prodEval f`. -/
lemma fiberPowerEval_eq_prodEval (f : ι → (V → V)) (m : ℕ) :
    fiberPowerEval f m = prodEval (fun _ : Fin m ↦ prodEval f) := rfl

/-- Evaluation of `Dynamics.fiberPowerEval` at fiber index $k \in \mathrm{Fin}\, m$. -/
@[simp, grind =] lemma fiberPowerEval_apply (f : ι → (V → V)) (m : ℕ) (x : Fin m → ι → V)
    (k : Fin m) : fiberPowerEval f m x k = prodEval f (x k) := rfl

/-- The $n$-th iterate of `Dynamics.fiberPowerEval f m` evaluates fiberwise as the $n$-th iterate
of `Dynamics.prodEval f`. -/
@[simp, grind =] theorem fiberPowerEval_iterate (f : ι → (V → V)) (m n : ℕ)
    (x : Fin m → ι → V) (k : Fin m) :
    (fiberPowerEval f m)^[n] x k = (prodEval f)^[n] (x k) :=
  prodEval_iterate (fun _ : Fin m ↦ prodEval f) n x k

/-- Full coordinatewise evaluation of the $n$-th iterate of `Dynamics.fiberPowerEval f m`. -/
theorem fiberPowerEval_iterate_apply (f : ι → (V → V)) (m n : ℕ) (x : Fin m → ι → V)
    (k : Fin m) (i : ι) :
    (fiberPowerEval f m)^[n] x k i = (f i)^[n] (x k i) := by
  rw [fiberPowerEval_iterate, prodEval_iterate]

/-- Over a finite index type $\iota$, a point $x : \mathrm{Fin}\, m \to \iota \to V$ is preperiodic
under `Dynamics.fiberPowerEval f m` if and only if every coordinate $x_{k, i}$ is preperiodic under
$f_i$. -/
theorem mem_singlePreperiodicSet_fiberPowerEval_iff [Finite ι] (f : ι → (V → V)) (m : ℕ)
    (x : Fin m → ι → V) :
    x ∈ singlePreperiodicSet (fiberPowerEval f m) ↔
      ∀ (k : Fin m) (i : ι), x k i ∈ singlePreperiodicSet (f i) := by
  rw [fiberPowerEval_eq_prodEval, mem_singlePreperiodicSet_prodEval_iff]
  simp only [mem_singlePreperiodicSet_prodEval_iff]

/-- Over a finite index type $\iota$, the preperiodic locus of `Dynamics.fiberPowerEval f m` is the
$m$-fold Cartesian product of `singlePreperiodicSet (prodEval f)`. -/
theorem singlePreperiodicSet_fiberPowerEval [Finite ι] (f : ι → (V → V)) (m : ℕ) :
    singlePreperiodicSet (fiberPowerEval f m) =
      Set.univ.pi (fun _ : Fin m ↦ Set.univ.pi (fun i ↦ singlePreperiodicSet (f i))) := by
  ext x
  rw [mem_singlePreperiodicSet_fiberPowerEval_iff]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]

end ProductSelfMaps

section DiagonalRelations

open Function

variable {V : Type*}

/-- The diagonal subset $\Delta_V = \{(x, y) \in V \times V \mid x = y\}$. -/
def diagSet : Set (V × V) := {p : V × V | p.1 = p.2}

/-- Definitional equality for `Dynamics.diagSet`. -/
lemma diagSet_def : (diagSet : Set (V × V)) = {p : V × V | p.1 = p.2} := rfl

/-- Membership characterization for `Dynamics.diagSet`: $p \in \Delta_V \iff p.1 = p.2$. -/
@[simp, grind =] lemma mem_diagSet_iff (p : V × V) : p ∈ diagSet ↔ p.1 = p.2 := Iff.rfl

/-- Pairwise product self-map $(f, g) : V \times V \to V \times V$ sending
$(x, y) \mapsto (f(x), g(y))$. -/
def pairEval (f g : V → V) (p : V × V) : V × V := (f p.1, g p.2)

/-- Definitional equality for `Dynamics.pairEval`. -/
lemma pairEval_def (f g : V → V) : pairEval f g = fun p : V × V ↦ (f p.1, g p.2) := rfl

/-- Pointwise evaluation formula for `Dynamics.pairEval`. -/
@[simp, grind =] lemma pairEval_apply (f g : V → V) (p : V × V) :
    pairEval f g p = (f p.1, g p.2) := rfl

/-- The $n$-th iterate of `Dynamics.pairEval f g` acts coordinatewise as $(f^{[n]}, g^{[n]})$. -/
@[simp, grind =] theorem pairEval_iterate (f g : V → V) (n : ℕ) (p : V × V) :
    (pairEval f g)^[n] p = ((f^[n]) p.1, (g^[n]) p.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, pairEval_apply]

/-- A pair $(x, y) \in V \times V$ is preperiodic under `Dynamics.pairEval f g` if and only if
$x \in \mathrm{Prep}(f)$ and $y \in \mathrm{Prep}(g)$. -/
theorem mem_singlePreperiodicSet_pairEval_iff (f g : V → V) (p : V × V) :
    p ∈ singlePreperiodicSet (pairEval f g) ↔
      p.1 ∈ singlePreperiodicSet f ∧ p.2 ∈ singlePreperiodicSet g := by
  constructor
  · rintro ⟨m, n, hmn, hEq⟩
    simp only [pairEval_iterate, Prod.mk.injEq] at hEq
    exact ⟨⟨m, n, hmn, hEq.1⟩, ⟨m, n, hmn, hEq.2⟩⟩
  · rintro ⟨h1, h2⟩
    rw [mem_singlePreperiodicSet_iff_finite_range] at h1 h2 ⊢
    refine (h1.prod h2).subset ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [pairEval_iterate]
    exact ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩

/-- The preperiodic locus of `Dynamics.pairEval f g` is the product
$\mathrm{Prep}(f) \times \mathrm{Prep}(g)$. -/
theorem singlePreperiodicSet_pairEval (f g : V → V) :
    singlePreperiodicSet (pairEval f g) = singlePreperiodicSet f ×ˢ singlePreperiodicSet g :=
  Set.ext fun p ↦ mem_singlePreperiodicSet_pairEval_iff f g p

/-- If $f^{[n]} = g^{[n]}$ and $f$ is surjective, then the diagonal $\Delta_V$ is fixed as a set
by $(f, g)^{[n]}$. -/
theorem diagSet_periodic_of_iterate_eq {f g : V → V} {n : ℕ} (hfg : f^[n] = g^[n])
    (hf : Function.Surjective f) :
    (pairEval f g)^[n] '' diagSet = diagSet := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, mem_diagSet_iff, pairEval_iterate]
  constructor
  · rintro ⟨⟨z, w⟩, hzw, hxy⟩
    dsimp only at hzw hxy
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    rw [hzw, hfg]
  · intro hxy
    subst hxy
    obtain ⟨z, hz⟩ := (hf.iterate n) x
    exact ⟨(z, z), rfl, Prod.ext hz (by rw [← hfg, hz])⟩

/-- If $(f, g)^{[n]}$ maps the diagonal $\Delta_V$ into itself, then $f^{[n]} = g^{[n]}$. -/
theorem iterate_eq_of_diagSet_mapsTo {f g : V → V} {n : ℕ}
    (h : (pairEval f g)^[n] '' diagSet ⊆ diagSet) : f^[n] = g^[n] := by
  funext x
  have hx : (pairEval f g)^[n] (x, x) ∈ diagSet := h ⟨(x, x), rfl, rfl⟩
  simpa only [pairEval_iterate, mem_diagSet_iff] using hx

/-- When $f : V \to V$ is surjective, the diagonal $\Delta_V$ satisfies
$(f, g)^{[n]}(\Delta_V) = \Delta_V$ if and only if $f^{[n]} = g^{[n]}$. -/
theorem diagSet_periodic_iff_iterate_eq {f g : V → V} {n : ℕ} (hf : Function.Surjective f) :
    (pairEval f g)^[n] '' diagSet = diagSet ↔ f^[n] = g^[n] :=
  ⟨fun h ↦ iterate_eq_of_diagSet_mapsTo h.subset, fun h ↦ diagSet_periodic_of_iterate_eq h hf⟩

/-- If $g^{[m]} \circ f^{[m]} = g^{[2m]}$ and $f$ is surjective, then the diagonal $\Delta_V$ is
preperiodic under $(f, g)$ with $(f, g)^{[2m]}(\Delta_V) = (f, g)^{[m]}(\Delta_V)$. -/
theorem diagSet_preperiodic_of_comp_rel {f g : V → V} {m : ℕ}
    (hgf : g^[m] ∘ f^[m] = g^[2 * m]) (hf : Function.Surjective f) :
    (pairEval f g)^[2 * m] '' diagSet = (pairEval f g)^[m] '' diagSet := by
  have h2m : 2 * m = m + m := Nat.two_mul m
  ext p
  simp only [Set.mem_image, mem_diagSet_iff, pairEval_iterate]
  constructor
  · rintro ⟨⟨z, w⟩, hzw, rfl⟩
    dsimp only at hzw; subst hzw
    refine ⟨((f^[m]) z, (f^[m]) z), rfl, ?_⟩
    dsimp only
    rw [← Function.iterate_add_apply f m m z, ← h2m]
    exact congrArg ((f^[2 * m]) z, ·) (congrFun hgf z)
  · rintro ⟨⟨z, w⟩, hzw, rfl⟩
    dsimp only at hzw; subst hzw
    obtain ⟨u, hu⟩ := (hf.iterate m) z
    refine ⟨(u, u), rfl, Prod.ext ?_ ?_⟩
    · dsimp only; rw [h2m, Function.iterate_add_apply, hu]
    · dsimp only; rw [← congrFun hgf u, Function.comp_apply, hu]

/-- Symmetric version of `Dynamics.diagSet_preperiodic_of_comp_rel`: if
$f^{[m]} \circ g^{[m]} = f^{[2m]}$ and $g$ is surjective, then
$(f, g)^{[2m]}(\Delta_V) = (f, g)^{[m]}(\Delta_V)$. -/
theorem diagSet_preperiodic_of_left_comp_rel {f g : V → V} {m : ℕ}
    (hfg : f^[m] ∘ g^[m] = f^[2 * m]) (hg : Function.Surjective g) :
    (pairEval f g)^[2 * m] '' diagSet = (pairEval f g)^[m] '' diagSet := by
  have hswap : ∀ k, (pairEval f g)^[k] '' diagSet =
      Prod.swap '' ((pairEval g f)^[k] '' diagSet) := by
    intro k; ext ⟨x, y⟩
    simp only [Set.mem_image, mem_diagSet_iff, pairEval_iterate, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨z, w, hzw, h1, h2⟩
      exact ⟨y, x, ⟨w, z, hzw.symm, h2, h1⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨z, w, hzw, h1, h2⟩, rfl, rfl⟩
      exact ⟨w, z, hzw.symm, h2, h1⟩
  rw [hswap (2 * m), hswap m, diagSet_preperiodic_of_comp_rel hfg hg]

/-- One-sided compositional relations are closed under all nonnegative integer multiples of the
exponent: if $g^{[m]} \circ f^{[m]} = g^{[2m]}$, then $g^{[rm]} \circ f^{[rm]} = g^{[2rm]}$ for
every $r \in \mathbb{N}$. -/
theorem comp_rel_right_mul {f g : V → V} {m : ℕ} (hgf : g^[m] ∘ f^[m] = g^[2 * m]) (r : ℕ) :
    g^[r * m] ∘ f^[r * m] = g^[2 * (r * m)] := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (r + 1) * m = r * m + m := by ring
    have h2 : r * m + m = m + r * m := Nat.add_comm _ _
    have h3 : r * m + 2 * m = 2 * m + r * m := Nat.add_comm _ _
    have h4 : 2 * m + 2 * (r * m) = 2 * ((r + 1) * m) := by ring
    calc
      g^[(r + 1) * m] ∘ f^[(r + 1) * m]
          = (g^[r * m] ∘ g^[m]) ∘ (f^[m] ∘ f^[r * m]) := by
            rw [h1, Function.iterate_add g (r * m) m, h2, Function.iterate_add f m (r * m)]
      _ = g^[r * m] ∘ g^[2 * m] ∘ f^[r * m] := by
            change g^[r * m] ∘ (g^[m] ∘ f^[m]) ∘ f^[r * m] = _; rw [hgf]
      _ = (g^[2 * m] ∘ g^[r * m]) ∘ f^[r * m] := by
            change (g^[r * m] ∘ g^[2 * m]) ∘ f^[r * m] = _
            rw [← Function.iterate_add g (r * m) (2 * m), h3,
              Function.iterate_add g (2 * m) (r * m)]
      _ = g^[2 * m] ∘ g^[2 * (r * m)] := by rw [Function.comp_assoc, ih]
      _ = g^[2 * ((r + 1) * m)] := by rw [← Function.iterate_add g (2 * m) (2 * (r * m)), h4]

/-- Two-sided compositional relations are closed under all nonnegative integer multiples of the
exponent. -/
theorem comp_rel_mul {f g : V → V} {m : ℕ} (hfg : f^[m] ∘ g^[m] = f^[2 * m])
    (hgf : g^[m] ∘ f^[m] = g^[2 * m]) (r : ℕ) :
    f^[r * m] ∘ g^[r * m] = f^[2 * (r * m)] ∧ g^[r * m] ∘ f^[r * m] = g^[2 * (r * m)] :=
  ⟨comp_rel_right_mul hfg r, comp_rel_right_mul hgf r⟩

/-- Given one-sided compositional relations $g^{[m_1]} \circ f^{[m_1]} = g^{[2m_1]}$ and
$f^{[m_2]} \circ g^{[m_2]} = f^{[2m_2]}$ with $m_1, m_2 > 0$, there exists a common positive
exponent $k \le m_1 m_2$ satisfying both compositional relations simultaneously. -/
theorem exists_common_comp_rel {f g : V → V} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hgf : g^[m₁] ∘ f^[m₁] = g^[2 * m₁]) (hfg : f^[m₂] ∘ g^[m₂] = f^[2 * m₂]) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m₁ * m₂ ∧ f^[k] ∘ g^[k] = f^[2 * k] ∧ g^[k] ∘ f^[k] = g^[2 * k] := by
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, le_rfl, comp_rel_right_mul hfg m₁, ?_⟩
  rw [Nat.mul_comm]
  exact comp_rel_right_mul hgf m₂

/-- Rapidly growing natural-number sequence $a_0 = 1$, $a_{j+1} = 2 a_j + q + 1$ used in the
pigeonhole extraction of compositional relations. -/
def pigeonholeSeq (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 * pigeonholeSeq q j + q + 1

/-- Base case of `Dynamics.pigeonholeSeq`: $a_0(q) = 1$. -/
@[simp, grind =] lemma pigeonholeSeq_zero (q : ℕ) : pigeonholeSeq q 0 = 1 := rfl

/-- Recurrence step of `Dynamics.pigeonholeSeq`: $a_{j+1}(q) = 2 a_j(q) + q + 1$. -/
@[simp, grind =] lemma pigeonholeSeq_succ (q j : ℕ) :
    pigeonholeSeq q (j + 1) = 2 * pigeonholeSeq q j + q + 1 := rfl

/-- Every term of `Dynamics.pigeonholeSeq` is strictly positive. -/
theorem pigeonholeSeq_pos (q j : ℕ) : 0 < pigeonholeSeq q j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => rw [pigeonholeSeq_succ]; omega

/-- For every offset $q \in \mathbb{N}$, `Dynamics.pigeonholeSeq q` is strictly increasing. -/
theorem pigeonholeSeq_strictMono (q : ℕ) : StrictMono (pigeonholeSeq q) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [pigeonholeSeq_succ]; have := pigeonholeSeq_pos q j; omega

/-- Pigeonhole gap step: for any step size $p > 0$, offset $q \in \mathbb{N}$, bound $B \in
\mathbb{N}$, and coloring $\mathrm{tag} : \mathbb{N} \to \mathrm{Fin}\, B$, there exist indices
$0 < n_1 < n_2 \le a_B(q)$ with $\mathrm{tag}(n_1) = \mathrm{tag}(n_2)$ and
$q + n_1 p \le (n_2 - n_1) p$. -/
theorem pigeonhole_comp_rel_step {p q B : ℕ} (hp : 0 < p) (tag : ℕ → Fin B) :
    ∃ n₁ n₂ : ℕ, 0 < n₁ ∧ n₁ < n₂ ∧ n₂ ≤ pigeonholeSeq q B ∧
      tag n₁ = tag n₂ ∧ q + n₁ * p ≤ (n₂ - n₁) * p := by
  obtain ⟨j₁, j₂, hne, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (B + 1) ↦ tag (pigeonholeSeq q j)) (by simp)
  have hpair : ∃ i₁ i₂ : Fin (B + 1), i₁.1 < i₂.1 ∧
      tag (pigeonholeSeq q i₁.1) = tag (pigeonholeSeq q i₂.1) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j₁, j₂, hlt, htag⟩
    · exact ⟨j₂, j₁, hgt, htag.symm⟩
  obtain ⟨i₁, i₂, hlt, heq⟩ := hpair
  refine ⟨pigeonholeSeq q i₁.1, pigeonholeSeq q i₂.1, pigeonholeSeq_pos q i₁.1,
    pigeonholeSeq_strictMono q hlt,
    (pigeonholeSeq_strictMono q).monotone (Nat.lt_succ_iff.mp i₂.2), heq, ?_⟩
  have hstep : 2 * pigeonholeSeq q i₁.1 + q + 1 ≤ pigeonholeSeq q i₂.1 :=
    (pigeonholeSeq_strictMono q).monotone (Nat.succ_le_of_lt hlt)
  have hmul : (pigeonholeSeq q i₁.1 + q + 1) * p ≤
      (pigeonholeSeq q i₂.1 - pigeonholeSeq q i₁.1) * p :=
    Nat.mul_le_mul_right p (by omega)
  have hq : q ≤ q * p := Nat.le_mul_of_pos_right q hp
  have hlin : q + pigeonholeSeq q i₁.1 * p ≤ (pigeonholeSeq q i₁.1 + q + 1) * p := by
    rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
  exact hlin.trans hmul

/-- Pigeonhole extraction of a one-sided compositional relation: if equal tags at $0 < n_1 < n_2$
imply $g^{[q + n_2 p]} = g^{[q + n_1 p]} \circ f^{[(n_2 - n_1) p]}$, then there exists a positive
exponent $m \le a_B(q) \cdot p$ satisfying $g^{[m]} \circ f^{[m]} = g^{[2m]}$. -/
theorem exists_comp_rel_of_tag_relation {f g : V → V} {p q B : ℕ} (hp : 0 < p) (tag : ℕ → Fin B)
    (htag : ∀ n₁ n₂ : ℕ, 0 < n₁ → n₁ < n₂ → tag n₁ = tag n₂ →
      g^[q + n₂ * p] = g^[q + n₁ * p] ∘ f^[(n₂ - n₁) * p]) :
    ∃ m : ℕ, 0 < m ∧ m ≤ pigeonholeSeq q B * p ∧ g^[m] ∘ f^[m] = g^[2 * m] := by
  obtain ⟨n₁, n₂, hn₁, hlt, hle, heq, hineq⟩ := pigeonhole_comp_rel_step (q := q) hp tag
  have hrel := htag n₁ n₂ hn₁ hlt heq
  let m : ℕ := (n₂ - n₁) * p
  let a : ℕ := q + n₁ * p
  have ham : q + n₂ * p = a + m := by
    have hsub : n₁ * p + (n₂ - n₁) * p = n₂ * p := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hlt.le]
    dsimp only [a, m]; omega
  refine ⟨m, Nat.mul_pos (Nat.sub_pos_of_lt hlt) hp,
    Nat.mul_le_mul_right p ((Nat.sub_le n₂ n₁).trans hle), ?_⟩
  have hcomp : g^[m - a] ∘ g^[a + m] = g^[m - a] ∘ (g^[a] ∘ f^[m]) := by
    rw [← ham]; exact congrArg (g^[m - a] ∘ ·) hrel
  have hlhs : g^[m - a] ∘ g^[a + m] = g^[2 * m] := by
    rw [← Function.iterate_add g (m - a) (a + m)]; congr 1; omega
  have hrhs : g^[m - a] ∘ (g^[a] ∘ f^[m]) = g^[m] ∘ f^[m] := by
    change (g^[m - a] ∘ g^[a]) ∘ f^[m] = g^[m] ∘ f^[m]
    rw [← Function.iterate_add g (m - a) a, Nat.sub_add_cancel hineq]
  exact hrhs.symm.trans (hcomp.symm.trans hlhs)

/-- Two-sided pigeonhole extraction: given tag colorings yielding left and right iterate relations
for $f$ and $g$, there exists a common positive exponent $k \le a_{B_1}(q_1) p_1 \cdot
a_{B_2}(q_2) p_2$ satisfying both $f^{[k]} \circ g^{[k]} = f^{[2k]}$ and
$g^{[k]} \circ f^{[k]} = g^{[2k]}$. -/
theorem exists_common_comp_rel_of_tag_relations {f g : V → V}
    {p₁ q₁ B₁ p₂ q₂ B₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (tag₁ : ℕ → Fin B₁) (tag₂ : ℕ → Fin B₂)
    (htag₁ : ∀ n₁ n₂ : ℕ, 0 < n₁ → n₁ < n₂ → tag₁ n₁ = tag₁ n₂ →
      g^[q₁ + n₂ * p₁] = g^[q₁ + n₁ * p₁] ∘ f^[(n₂ - n₁) * p₁])
    (htag₂ : ∀ n₁ n₂ : ℕ, 0 < n₁ → n₁ < n₂ → tag₂ n₁ = tag₂ n₂ →
      f^[q₂ + n₂ * p₂] = f^[q₂ + n₁ * p₂] ∘ g^[(n₂ - n₁) * p₂]) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (pigeonholeSeq q₁ B₁ * p₁) * (pigeonholeSeq q₂ B₂ * p₂) ∧
      f^[k] ∘ g^[k] = f^[2 * k] ∧ g^[k] ∘ f^[k] = g^[2 * k] := by
  obtain ⟨m₁, hm₁_pos, hm₁_le, hgf⟩ := exists_comp_rel_of_tag_relation hp₁ tag₁ htag₁
  obtain ⟨m₂, hm₂_pos, hm₂_le, hfg⟩ := exists_comp_rel_of_tag_relation hp₂ tag₂ htag₂
  obtain ⟨k, hk_pos, hk_le, h1, h2⟩ := exists_common_comp_rel hm₁_pos hm₂_pos hgf hfg
  exact ⟨k, hk_pos, hk_le.trans (Nat.mul_le_mul hm₁_le hm₂_le), h1, h2⟩

end DiagonalRelations

namespace RatMap

section ProductRatMap

variable {ι K : Type*} [Field K] {d : ι → ℕ}

/-- Coordinatewise projective evaluation of an $\iota$-indexed family of rational maps
$f_i \in \mathrm{Rat}_{d_i}(K)$ on $(\mathbb{P}^1(K))^\iota$. -/
noncomputable def prodEval (f : ∀ i, RatMap (d i) K) : (ι → P1 K) → (ι → P1 K) :=
  Dynamics.prodEval (fun i ↦ (f i).evalP1)

/-- Definitional equality for `Dynamics.RatMap.prodEval`. -/
lemma prodEval_def (f : ∀ i, RatMap (d i) K) :
    prodEval f = Dynamics.prodEval (fun i ↦ (f i).evalP1) := rfl

/-- Coordinatewise evaluation of `Dynamics.RatMap.prodEval`. -/
@[simp, grind =] lemma prodEval_apply (f : ∀ i, RatMap (d i) K) (x : ι → P1 K) (i : ι) :
    prodEval f x i = (f i).evalP1 (x i) := rfl

/-- The $n$-th iterate of `Dynamics.RatMap.prodEval f` acts coordinatewise as the $n$-th iterate
of `(f i).evalP1`. -/
@[simp, grind =] theorem prodEval_iterate (f : ∀ i, RatMap (d i) K) (n : ℕ) (x : ι → P1 K)
    (i : ι) : (prodEval f)^[n] x i = ((f i).evalP1)^[n] (x i) :=
  Dynamics.prodEval_iterate (fun j ↦ (f j).evalP1) n x i

/-- The $n$-th iterate of `Dynamics.RatMap.prodEval f` evaluates coordinatewise as the rational
map iterate `(f i).iterate n`. -/
theorem prodEval_iterate_eq_evalP1_iterate (f : ∀ i, RatMap (d i) K) (n : ℕ) (x : ι → P1 K)
    (i : ι) : (prodEval f)^[n] x i = ((f i).iterate n).evalP1 (x i) := by
  rw [prodEval_iterate, evalP1_iterate]

/-- Over a finite index type $\iota$, a point $x : \iota \to \mathbb{P}^1(K)$ is preperiodic under
`Dynamics.RatMap.prodEval f` if and only if each coordinate $x_i$ is preperiodic under $f_i$. -/
theorem mem_singlePreperiodicSet_prodEval_iff [Finite ι] (f : ∀ i, RatMap (d i) K)
    (x : ι → P1 K) :
    x ∈ singlePreperiodicSet (prodEval f) ↔
      ∀ i : ι, x i ∈ singlePreperiodicSet (f i).evalP1 :=
  Dynamics.mem_singlePreperiodicSet_prodEval_iff (fun i ↦ (f i).evalP1) x

/-- Over a finite index type $\iota$, the preperiodic locus of `Dynamics.RatMap.prodEval f` is the
Cartesian product of the coordinate preperiodic loci on $\mathbb{P}^1(K)$. -/
theorem singlePreperiodicSet_prodEval [Finite ι] (f : ∀ i, RatMap (d i) K) :
    singlePreperiodicSet (prodEval f) = Set.univ.pi (fun i ↦ singlePreperiodicSet (f i).evalP1) :=
  Dynamics.singlePreperiodicSet_prodEval (fun i ↦ (f i).evalP1)

/-- Over a finite index type $\iota$, replacing each coordinate rational map $f_i$ by a positive
dynamical iterate `f_i.iterate (a i)` ($a_i > 0$) preserves the preperiodic locus of
`Dynamics.RatMap.prodEval`. -/
theorem singlePreperiodicSet_prodEval_iterate [Finite ι] (f : ∀ i, RatMap (d i) K) (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) :
    singlePreperiodicSet (prodEval (fun i ↦ (f i).iterate (a i))) =
      singlePreperiodicSet (prodEval f) := by
  have heq : prodEval (fun i ↦ (f i).iterate (a i)) =
      Dynamics.prodEval (fun i ↦ ((f i).evalP1)^[a i]) :=
    funext fun x ↦ funext fun i ↦ by rw [prodEval_apply, evalP1_iterate, Dynamics.prodEval_apply]
  rw [heq, prodEval_def]
  exact Dynamics.singlePreperiodicSet_prodEval_iterate (fun i ↦ (f i).evalP1) a ha

end ProductRatMap

section AlgClosedSurjective

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field $K$, every rational map $f \in \mathrm{Rat}_d(K)$ of degree
$d \ge 1$ induces a surjective self-map `Dynamics.RatMap.evalP1` on $\mathbb{P}^1(K)$. -/
theorem surjective_evalP1 {d : ℕ} (hd : 1 ≤ d) (f : RatMap d K) :
    Function.Surjective f.evalP1 := by
  induction f using RatMap.induction_on with
  | mk p q h =>
    intro w
    obtain ⟨z, hz⟩ := MvPolynomial.surjective_homEvalP1 (K := K) (L := K) hd
      (Polynomial.isHomogeneous_homogenize p) (Polynomial.isHomogeneous_homogenize q)
      (h.hasNoCommonProjRoot (L := K)) w
    exact ⟨z, by rw [evalP1_mkPair, Polynomial.evalP1_def, hz]⟩

/-- Over an algebraically closed field $K$, a coordinatewise product of rational maps of degrees
$d_i \ge 1$ induces a surjective self-map on $(\mathbb{P}^1(K))^\iota$. -/
theorem surjective_prodEval {ι : Type*} {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    (f : ∀ i, RatMap (d i) K) : Function.Surjective (prodEval f) := by
  intro y
  choose x hx using fun i ↦ surjective_evalP1 (hd i) (f i) (y i)
  exact ⟨x, funext hx⟩

/-- Over an algebraically closed field $K$, for rational maps $f \in \mathrm{Rat}_{d_1}(K)$ with
$d_1 \ge 1$ and $g \in \mathrm{Rat}_{d_2}(K)$, the diagonal of $\mathbb{P}^1(K)^2$ is fixed by
$(f, g)^{[n]}$ if and only if $f^{[n]}$ and $g^{[n]}$ induce the same map on $\mathbb{P}^1(K)$. -/
theorem diagSet_periodic_iff {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (f : RatMap d₁ K) (g : RatMap d₂ K)
    (n : ℕ) :
    (pairEval f.evalP1 g.evalP1)^[n] '' diagSet = diagSet ↔
      (f.iterate n).evalP1 = (g.iterate n).evalP1 := by
  rw [evalP1_iterate, evalP1_iterate]
  exact diagSet_periodic_iff_iterate_eq (surjective_evalP1 hd₁ f)

/-- Over an algebraically closed field $K$, if $d_1 \ge 1$ and $f \in \mathrm{Rat}_{d_1}(K)$,
$g \in \mathrm{Rat}_{d_2}(K)$ satisfy $g^{[m]} \circ f^{[m]} = g^{[2m]}$ on $\mathbb{P}^1(K)$,
then the diagonal of $\mathbb{P}^1(K)^2$ satisfies
$(f, g)^{[2m]}(\Delta) = (f, g)^{[m]}(\Delta)$. -/
theorem diagSet_preperiodic_of_comp_rel {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁)
    (f : RatMap d₁ K) (g : RatMap d₂ K) {m : ℕ}
    (hgf : g.evalP1^[m] ∘ f.evalP1^[m] = g.evalP1^[2 * m]) :
    (pairEval f.evalP1 g.evalP1)^[2 * m] '' diagSet =
      (pairEval f.evalP1 g.evalP1)^[m] '' diagSet :=
  Dynamics.diagSet_preperiodic_of_comp_rel hgf (surjective_evalP1 hd₁ f)

/-- Symmetric version of `Dynamics.RatMap.diagSet_preperiodic_of_comp_rel`: over an algebraically
closed field $K$, if $d_2 \ge 1$ and $f^{[m]} \circ g^{[m]} = f^{[2m]}$ on $\mathbb{P}^1(K)$, then
$(f, g)^{[2m]}(\Delta) = (f, g)^{[m]}(\Delta)$. -/
theorem diagSet_preperiodic_of_left_comp_rel {d₁ d₂ : ℕ} (hd₂ : 1 ≤ d₂)
    (f : RatMap d₁ K) (g : RatMap d₂ K) {m : ℕ}
    (hfg : f.evalP1^[m] ∘ g.evalP1^[m] = f.evalP1^[2 * m]) :
    (pairEval f.evalP1 g.evalP1)^[2 * m] '' diagSet =
      (pairEval f.evalP1 g.evalP1)^[m] '' diagSet :=
  Dynamics.diagSet_preperiodic_of_left_comp_rel hfg (surjective_evalP1 hd₂ g)

end AlgClosedSurjective

end RatMap

section ConcreteWitnesses

open Polynomial

private lemma ratMapSq_eq_mkPair :
    ratMapSq = RatMap.mkPair (X ^ 2 : ℚ[X]) 1 isRationalMapPair_X_sq_one := rfl

private lemma ratMapSqAddOne_eq_mkPair :
    ratMapSqAddOne = RatMap.mkPair (X ^ 2 + 1 : ℚ[X]) 1 isRationalMapPair_X_sq_add_one_one := rfl

/-- Projective evaluation of `Dynamics.ratMapSq` on an affine point $\iota(x) \in
\mathbb{P}^1(\mathbb{Q})$ equals $\iota(x^2)$. -/
lemma evalP1_ratMapSq_finite (x : ℚ) : ratMapSq.evalP1 (P1.finite x) = P1.finite (x ^ 2) := by
  rw [ratMapSq_eq_mkPair, RatMap.evalP1_mkPair,
    Polynomial.evalP1_one_right_finite (Polynomial.natDegree_X_pow_le 2)]
  simp

/-- Projective evaluation of `Dynamics.ratMapSq` fixes $\infty \in \mathbb{P}^1(\mathbb{Q})$. -/
lemma evalP1_ratMapSq_infty : ratMapSq.evalP1 P1.infty = P1.infty := by
  rw [ratMapSq_eq_mkPair, RatMap.evalP1_mkPair, Polynomial.evalP1_infty]
  simp [Polynomial.coeff_one]

/-- Projective evaluation of `Dynamics.ratMapSqAddOne` on an affine point $\iota(x) \in
\mathbb{P}^1(\mathbb{Q})$ equals $\iota(x^2 + 1)$. -/
lemma evalP1_ratMapSqAddOne_finite (x : ℚ) :
    ratMapSqAddOne.evalP1 (P1.finite x) = P1.finite (x ^ 2 + 1) := by
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [ratMapSqAddOne_eq_mkPair, RatMap.evalP1_mkPair, Polynomial.evalP1_one_right_finite hdeg]
  simp

/-- Projective evaluation of `Dynamics.ratMapSqAddOne` fixes
$\infty \in \mathbb{P}^1(\mathbb{Q})$. -/
lemma evalP1_ratMapSqAddOne_infty : ratMapSqAddOne.evalP1 P1.infty = P1.infty := by
  rw [ratMapSqAddOne_eq_mkPair, RatMap.evalP1_mkPair, Polynomial.evalP1_infty]
  simp [Polynomial.coeff_one]

private lemma ratMapSqAddOne_iterate_finite (x : ℚ) (n : ℕ) :
    ratMapSqAddOne.evalP1^[n] (P1.finite x) = P1.finite ((fun t : ℚ ↦ t ^ 2 + 1)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      evalP1_ratMapSqAddOne_finite]

private lemma ratMapSq_iterate_finite (x : ℚ) (n : ℕ) :
    ratMapSq.evalP1^[n] (P1.finite x) = P1.finite ((fun t : ℚ ↦ t ^ 2)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, evalP1_ratMapSq_finite]

/-- Every affine point $\iota(x) \in \mathbb{P}^1(\mathbb{Q})$ has a strictly increasing forward
orbit under `Dynamics.ratMapSqAddOne`, hence is not preperiodic. -/
theorem notMem_singlePreperiodicSet_ratMapSqAddOne_finite (x : ℚ) :
    P1.finite x ∉ singlePreperiodicSet ratMapSqAddOne.evalP1 := by
  have hmono : StrictMono (fun n : ℕ ↦ (fun t : ℚ ↦ t ^ 2 + 1)^[n] x) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    set y : ℚ := (fun t : ℚ ↦ t ^ 2 + 1)^[n] x
    nlinarith [sq_nonneg (2 * y - 1)]
  rintro ⟨m, n, hmn, hEq⟩
  rw [ratMapSqAddOne_iterate_finite, ratMapSqAddOne_iterate_finite, P1.finite_inj] at hEq
  exact (hmono hmn).ne hEq

/-- The affine point $\iota(2) \in \mathbb{P}^1(\mathbb{Q})$ has a strictly increasing forward
orbit under `Dynamics.ratMapSq`, hence is not preperiodic. -/
theorem notMem_singlePreperiodicSet_ratMapSq_two :
    P1.finite (2 : ℚ) ∉ singlePreperiodicSet ratMapSq.evalP1 := by
  have hge : ∀ n : ℕ, (2 : ℚ) ≤ (fun t : ℚ ↦ t ^ 2)^[n] 2 := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; nlinarith
  have hmono : StrictMono (fun n : ℕ ↦ (fun t : ℚ ↦ t ^ 2)^[n] (2 : ℚ)) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [Function.iterate_succ_apply']; have := hge n; nlinarith
  rintro ⟨m, n, hmn, hEq⟩
  rw [ratMapSq_iterate_finite, ratMapSq_iterate_finite, P1.finite_inj] at hEq
  exact (hmono hmn).ne hEq

/-- Concrete preperiodic witness in $\mathbb{P}^1(\mathbb{Q})^2$: the point $(\iota(-1), \infty)$
is preperiodic under `RatMap.prodEval ![ratMapSq, ratMapSqAddOne]`. -/
theorem mem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne :
    ![P1.finite (-1 : ℚ), (P1.infty : P1 ℚ)] ∈
      singlePreperiodicSet
        (RatMap.prodEval (d := fun _ : Fin 2 ↦ 2) ![ratMapSq, ratMapSqAddOne]) := by
  rw [RatMap.mem_singlePreperiodicSet_prodEval_iff]
  intro i; fin_cases i
  · exact ⟨1, 2, by decide, by simp [evalP1_ratMapSq_finite]⟩
  · exact ⟨0, 1, Nat.zero_lt_one, by simp [evalP1_ratMapSqAddOne_infty]⟩

/-- Concrete non-preperiodic witness in $\mathbb{P}^1(\mathbb{Q})^2$: the point
$(\iota(0), \iota(0))$ is not preperiodic under `RatMap.prodEval ![ratMapSq, ratMapSqAddOne]`. -/
theorem notMem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne_zero :
    ![P1.finite (0 : ℚ), P1.finite (0 : ℚ)] ∉
      singlePreperiodicSet
        (RatMap.prodEval (d := fun _ : Fin 2 ↦ 2) ![ratMapSq, ratMapSqAddOne]) := by
  rw [RatMap.mem_singlePreperiodicSet_prodEval_iff]
  exact fun h ↦ notMem_singlePreperiodicSet_ratMapSqAddOne_finite 0 (h 1)

/-- Concrete non-preperiodic witness in $\mathbb{P}^1(\mathbb{Q})^2$: the point $(\iota(2), \infty)$
is not preperiodic under `RatMap.prodEval ![ratMapSq, ratMapSqAddOne]`. -/
theorem notMem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne_two :
    ![P1.finite (2 : ℚ), (P1.infty : P1 ℚ)] ∉
      singlePreperiodicSet
        (RatMap.prodEval (d := fun _ : Fin 2 ↦ 2) ![ratMapSq, ratMapSqAddOne]) := by
  rw [RatMap.mem_singlePreperiodicSet_prodEval_iff]
  exact fun h ↦ notMem_singlePreperiodicSet_ratMapSq_two (h 0)

/-- Non-vacuity witness that `singlePreperiodicSet (RatMap.prodEval ...)` is inhabited on
$\mathrm{Fin}\, 2 \to \mathbb{P}^1(\mathbb{Q})$. -/
lemma exists_mem_singlePreperiodicSet_prodEval_ratMap :
    ∃ x : Fin 2 → P1 ℚ,
      x ∈ singlePreperiodicSet
        (RatMap.prodEval (d := fun _ : Fin 2 ↦ 2) ![ratMapSq, ratMapSqAddOne]) :=
  ⟨![P1.finite (-1 : ℚ), P1.infty], mem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne⟩

/-- Non-tautology witness that `singlePreperiodicSet (RatMap.prodEval ...)` is a proper subset of
$\mathrm{Fin}\, 2 \to \mathbb{P}^1(\mathbb{Q})$. -/
lemma exists_notMem_singlePreperiodicSet_prodEval_ratMap :
    ∃ x : Fin 2 → P1 ℚ,
      x ∉ singlePreperiodicSet
        (RatMap.prodEval (d := fun _ : Fin 2 ↦ 2) ![ratMapSq, ratMapSqAddOne]) :=
  ⟨![P1.finite (0 : ℚ), P1.finite (0 : ℚ)],
    notMem_singlePreperiodicSet_prodEval_ratMapSq_ratMapSqAddOne_zero⟩

/-- Non-vacuity witness for `Dynamics.diagSet` on $\mathbb{Q} \times \mathbb{Q}$. -/
lemma exists_mem_diagSet_rat : ∃ p : ℚ × ℚ, p ∈ diagSet := ⟨(0, 0), rfl⟩

/-- Non-tautology witness for `Dynamics.diagSet` on $\mathbb{Q} \times \mathbb{Q}$. -/
lemma exists_notMem_diagSet_rat : ∃ p : ℚ × ℚ, p ∉ diagSet := ⟨(0, 1), by simp⟩

/-- Concrete nontrivial witness of diagonal periodicity on $\mathbb{Q} \times \mathbb{Q}$: for
$f(x) = -x$ and $g(x) = x$, $(f, g)^{[2]}(\Delta_{\mathbb{Q}}) = \Delta_{\mathbb{Q}}$. -/
theorem diagSet_periodic_neg_id_two :
    (pairEval (fun x : ℚ ↦ -x) (id : ℚ → ℚ))^[2] '' diagSet = diagSet := by
  refine diagSet_periodic_of_iterate_eq ?_ (fun y ↦ ⟨-y, neg_neg y⟩)
  funext x
  simp [Function.iterate_succ_apply]

/-- Concrete nontrivial witness of diagonal non-periodicity on $\mathbb{Q} \times \mathbb{Q}$: for
$f(x) = -x$ and $g(x) = x$, $(f, g)^{[1]}(\Delta_{\mathbb{Q}}) \neq \Delta_{\mathbb{Q}}$. -/
theorem diagSet_not_periodic_neg_id_one :
    (pairEval (fun x : ℚ ↦ -x) (id : ℚ → ℚ))^[1] '' diagSet ≠ diagSet := by
  rw [ne_eq, diagSet_periodic_iff_iterate_eq (fun y ↦ ⟨-y, neg_neg y⟩)]
  intro h
  have h1 := congrFun h (1 : ℚ)
  norm_num at h1

end ConcreteWitnesses

end Dynamics
