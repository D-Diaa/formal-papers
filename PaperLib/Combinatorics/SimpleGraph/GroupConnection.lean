module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Group

/-!
# Group-Valued Connections on Simple Graphs

This module defines group-valued connections (discrete gauge fields / voltage assignments) on a
simple graph `G` with structure group `Γ`, together with gauge transformations, elementary
single-vertex gauge decompositions, walk holonomy, loop monodromy, flatness, and finite support.

## Main definitions

* `SimpleGraph.GroupConnection`: a `Γ`-valued skew-symmetric assignment on oriented edges of `G`.
* `SimpleGraph.trivialConnection`: the identically-`1` connection on `G`.
* `SimpleGraph.GroupConnection.gaugeTransform`: the action of a vertex gauge `g : V → Γ`.
* `SimpleGraph.GroupConnection.GaugeEquivalent`: equivalence of connections modulo gauge.
* `SimpleGraph.GroupConnection.elementaryGauge`: a single-vertex gauge supported at one vertex.
* `SimpleGraph.GroupConnection.walkHolonomy`: ordered product of connection values along a walk.
* `SimpleGraph.GroupConnection.IsFlatOnWalk`: trivial holonomy along a given closed walk.
* `SimpleGraph.GroupConnection.IsFlat`: trivial holonomy along every closed walk.
* `SimpleGraph.GroupConnection.HasFiniteSupport`: triviality outside edges incident to a finite
  vertex set.

## Main results

* `SimpleGraph.GroupConnection.gaugeTransform_eq_foldl_elementaryGauge`: every finitely supported
  gauge transformation decomposes as a finite composition of elementary single-vertex gauge
  transformations.
* `SimpleGraph.GroupConnection.walkHolonomy_gaugeTransform`: gauge transformation conjugates walk
  holonomy by the gauge values at the endpoints.
* `SimpleGraph.GroupConnection.gaugeEquivalent_iff_monodromy_conj`: on a connected graph, two
  connections are gauge equivalent if and only if their loop monodromy representations at a fixed
  basepoint are globally conjugate in `Γ`.
* `SimpleGraph.GroupConnection.isFlat_iff_gaugeEquivalent_trivial`: on a connected graph, a
  connection is flat if and only if it is gauge equivalent to the trivial connection.

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph

universe u v

/-- A `Γ`-valued connection (discrete gauge field) on a simple graph `G`: each oriented edge
`u ~ v` carries a group element `val h : Γ`, and reversing the edge inverts the element. -/
structure GroupConnection {V : Type u} (G : SimpleGraph V) (Γ : Type v) [Group Γ] where
  /-- The group element assigned to each oriented edge `(u, v)`. -/
  val : ∀ ⦃u v : V⦄, G.Adj u v → Γ
  /-- Reversing an oriented edge inverts its assigned group element. -/
  symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), val h.symm = (val h)⁻¹

/-- The trivial `Γ`-valued connection on `G`, assigning `1 : Γ` to every oriented edge. -/
def trivialConnection {V : Type u} (G : SimpleGraph V) (Γ : Type v) [Group Γ] :
    GroupConnection G Γ where
  val _ _ _ := 1
  symm _ _ _ := inv_one.symm

/-- Definitional unfolding of `trivialConnection`. -/
theorem trivialConnection_def {V : Type u} (G : SimpleGraph V) (Γ : Type v) [Group Γ] :
    trivialConnection G Γ = ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ inv_one.symm⟩ := by
  rfl

/-- Evaluating the trivial connection on any oriented edge yields `1`. -/
@[simp]
theorem trivialConnection_val {V : Type u} (G : SimpleGraph V) (Γ : Type v) [Group Γ]
    {u v : V} (h : G.Adj u v) :
    (trivialConnection G Γ).val h = 1 := by
  rfl

section Basic

variable {V : Type u} {G : SimpleGraph V} {Γ : Type v} [Group Γ]

namespace GroupConnection

/-- Two connections are equal if they agree on every oriented edge. -/
@[ext]
theorem ext {U₁ U₂ : GroupConnection G Γ}
    (h : ∀ ⦃u v : V⦄ (hadj : G.Adj u v), U₁.val hadj = U₂.val hadj) : U₁ = U₂ := by
  cases U₁
  cases U₂
  simp only [GroupConnection.mk.injEq]
  funext u v hadj
  exact h hadj

@[simp]
theorem val_symm (U : GroupConnection G Γ) {u v : V} (h : G.Adj u v) :
    U.val h.symm = (U.val h)⁻¹ :=
  U.symm h

theorem val_mul_val_symm (U : GroupConnection G Γ) {u v : V} (h : G.Adj u v) :
    U.val h * U.val h.symm = 1 := by
  rw [val_symm U h, mul_inv_cancel]

theorem val_symm_mul_val (U : GroupConnection G Γ) {u v : V} (h : G.Adj u v) :
    U.val h.symm * U.val h = 1 := by
  rw [val_symm U h, inv_mul_cancel]

/-! ### Gauge transformations -/

/-- Apply a vertex gauge `g : V → Γ` to a connection `U`, sending the value on `u ~ v` to
`g u * U.val h * (g v)⁻¹`. -/
def gaugeTransform (g : V → Γ) (U : GroupConnection G Γ) : GroupConnection G Γ where
  val {u v} h := g u * U.val h * (g v)⁻¹
  symm {u v} h := by
    rw [U.symm h]
    group

theorem gaugeTransform_def (g : V → Γ) (U : GroupConnection G Γ) :
    gaugeTransform g U =
      ⟨fun {u v} h ↦ g u * U.val h * (g v)⁻¹, fun {u v} h ↦ by rw [U.symm h]; group⟩ := by
  rfl

@[simp]
theorem gaugeTransform_val (g : V → Γ) (U : GroupConnection G Γ)
    {u v : V} (h : G.Adj u v) :
    (gaugeTransform g U).val h = g u * U.val h * (g v)⁻¹ := by
  rfl

@[simp]
theorem gaugeTransform_one (U : GroupConnection G Γ) :
    gaugeTransform (fun _ ↦ (1 : Γ)) U = U := by
  ext u v h
  simp

theorem gaugeTransform_mul (g₁ g₂ : V → Γ) (U : GroupConnection G Γ) :
    gaugeTransform (fun v ↦ g₁ v * g₂ v) U = gaugeTransform g₁ (gaugeTransform g₂ U) := by
  ext u v h
  simp only [gaugeTransform_val]
  group

@[simp]
theorem gaugeTransform_inv_cancel (g : V → Γ) (U : GroupConnection G Γ) :
    gaugeTransform (fun v ↦ (g v)⁻¹) (gaugeTransform g U) = U := by
  rw [← gaugeTransform_mul]
  ext u v h
  simp

@[simp]
theorem gaugeTransform_cancel_inv (g : V → Γ) (U : GroupConnection G Γ) :
    gaugeTransform g (gaugeTransform (fun v ↦ (g v)⁻¹) U) = U := by
  rw [← gaugeTransform_mul]
  ext u v h
  simp

/-- Two connections are gauge equivalent if one is obtained from the other by a gauge
transformation. -/
def GaugeEquivalent (U₁ U₂ : GroupConnection G Γ) : Prop :=
  ∃ g : V → Γ, gaugeTransform g U₁ = U₂

theorem gaugeEquivalent_def :
    (GaugeEquivalent (G := G) (Γ := Γ)) =
      fun U₁ U₂ ↦ ∃ g : V → Γ, gaugeTransform g U₁ = U₂ := by
  rfl

@[simp]
theorem gaugeEquivalent_iff (U₁ U₂ : GroupConnection G Γ) :
    GaugeEquivalent U₁ U₂ ↔ ∃ g : V → Γ, gaugeTransform g U₁ = U₂ := by
  rfl

theorem gaugeEquivalent_refl (U : GroupConnection G Γ) : GaugeEquivalent U U :=
  ⟨fun _ ↦ 1, gaugeTransform_one U⟩

theorem gaugeEquivalent_symm {U₁ U₂ : GroupConnection G Γ}
    (h : GaugeEquivalent U₁ U₂) : GaugeEquivalent U₂ U₁ := by
  rcases h with ⟨g, rfl⟩
  exact ⟨fun v ↦ (g v)⁻¹, gaugeTransform_inv_cancel g U₁⟩

theorem gaugeEquivalent_trans {U₁ U₂ U₃ : GroupConnection G Γ}
    (h₁₂ : GaugeEquivalent U₁ U₂) (h₂₃ : GaugeEquivalent U₂ U₃) :
    GaugeEquivalent U₁ U₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  exact ⟨fun v ↦ g₂ v * g₁ v, gaugeTransform_mul g₂ g₁ U₁⟩

/-- Gauge equivalence is an equivalence relation on `GroupConnection G Γ`. -/
theorem gaugeEquivalent_equivalence :
    Equivalence (GaugeEquivalent (G := G) (Γ := Γ)) :=
  ⟨gaugeEquivalent_refl, fun h ↦ gaugeEquivalent_symm h,
    fun h₁ h₂ ↦ gaugeEquivalent_trans h₁ h₂⟩

/-! ### Elementary gauge transformations -/

/-- The elementary gauge transformation supported at a single vertex `v`, taking value `γ` at `v`
and `1` elsewhere. -/
def elementaryGauge [DecidableEq V] (v : V) (γ : Γ) : V → Γ :=
  fun w ↦ if w = v then γ else 1

theorem elementaryGauge_def [DecidableEq V] (v : V) (γ : Γ) :
    elementaryGauge v γ = fun w ↦ if w = v then γ else 1 := by
  rfl

@[simp]
theorem elementaryGauge_apply_self [DecidableEq V] (v : V) (γ : Γ) :
    elementaryGauge v γ v = γ := by
  simp [elementaryGauge_def]

@[simp]
theorem elementaryGauge_apply_of_ne [DecidableEq V] {v w : V} (h : w ≠ v) (γ : Γ) :
    elementaryGauge v γ w = 1 := by
  simp [elementaryGauge_def, h]

theorem gaugeTransform_elementaryGauge_out [DecidableEq V] (v : V) (γ : Γ)
    (U : GroupConnection G Γ) {w : V} (h : G.Adj v w) :
    (gaugeTransform (elementaryGauge v γ) U).val h = γ * U.val h := by
  have hne : w ≠ v := (G.ne_of_adj h).symm
  simp [hne]

theorem gaugeTransform_elementaryGauge_in [DecidableEq V] (v : V) (γ : Γ)
    (U : GroupConnection G Γ) {u : V} (h : G.Adj u v) :
    (gaugeTransform (elementaryGauge v γ) U).val h = U.val h * γ⁻¹ := by
  have hne : u ≠ v := G.ne_of_adj h
  simp [hne]

theorem gaugeTransform_elementaryGauge_disjoint [DecidableEq V] (v : V) (γ : Γ)
    (U : GroupConnection G Γ) {u w : V} (h : G.Adj u w) (hu : u ≠ v) (hw : w ≠ v) :
    (gaugeTransform (elementaryGauge v γ) U).val h = U.val h := by
  simp [hu, hw]

/-- Composing elementary gauge transformations along a duplicate-free list `l` of vertices applies
the gauge `g` restricted to `l` (and `1` outside `l`). -/
theorem foldl_elementaryGauge_eq [DecidableEq V] (l : List V) (hl : l.Nodup)
    (g : V → Γ) (U : GroupConnection G Γ) :
    l.foldl (fun U' v ↦ gaugeTransform (elementaryGauge v (g v)) U') U =
      gaugeTransform (fun w ↦ if w ∈ l then g w else 1) U := by
  induction l generalizing U with
  | nil =>
    simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hat, ht⟩
    simp only [List.foldl_cons]
    rw [ih ht (gaugeTransform (elementaryGauge a (g a)) U), ← gaugeTransform_mul]
    congr 1
    funext w
    by_cases hwa : w = a
    · subst hwa
      simp [hat]
    · simp [hwa]

/-- Every finitely supported gauge transformation equals a finite composition of elementary
single-vertex gauge transformations over its support. -/
theorem gaugeTransform_eq_foldl_elementaryGauge [DecidableEq V]
    (s : Finset V) (g : V → Γ) (hs : ∀ v ∉ s, g v = 1) (U : GroupConnection G Γ) :
    gaugeTransform g U =
      s.toList.foldl (fun U' v ↦ gaugeTransform (elementaryGauge v (g v)) U') U := by
  rw [foldl_elementaryGauge_eq s.toList s.nodup_toList g U]
  congr 1
  funext w
  by_cases hw : w ∈ s
  · simp [hw]
  · simp [hw, hs w hw]

/-- On a finite vertex type, every gauge transformation decomposes as a finite composition of
elementary single-vertex gauge transformations. -/
theorem gaugeTransform_eq_foldl_elementaryGauge_univ [DecidableEq V] [Fintype V]
    (g : V → Γ) (U : GroupConnection G Γ) :
    gaugeTransform g U =
      (Finset.univ : Finset V).toList.foldl
        (fun U' v ↦ gaugeTransform (elementaryGauge v (g v)) U') U :=
  gaugeTransform_eq_foldl_elementaryGauge Finset.univ g
    (fun v hv ↦ absurd (Finset.mem_univ v) hv) U

/-! ### Walk holonomy and loop monodromy -/

/-- The holonomy of a connection `U` along a walk `p`, defined as the ordered product of the
connection values on the edges traversed by `p`. -/
def walkHolonomy (U : GroupConnection G Γ) : ∀ ⦃u v : V⦄, G.Walk u v → Γ
  | _, _, .nil => 1
  | _, _, .cons h p => U.val h * walkHolonomy U p

@[simp]
theorem walkHolonomy_nil (U : GroupConnection G Γ) (u : V) :
    U.walkHolonomy (Walk.nil : G.Walk u u) = 1 := by
  rfl

@[simp]
theorem walkHolonomy_cons (U : GroupConnection G Γ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    U.walkHolonomy (Walk.cons h p) = U.val h * U.walkHolonomy p := by
  rfl

@[simp]
theorem walkHolonomy_copy (U : GroupConnection G Γ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    U.walkHolonomy (p.copy hu hv) = U.walkHolonomy p := by
  subst hu
  subst hv
  rfl

@[simp]
theorem walkHolonomy_append (U : GroupConnection G Γ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    U.walkHolonomy (p.append q) = U.walkHolonomy p * U.walkHolonomy q := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp [Walk.cons_append, ih, mul_assoc]

@[simp]
theorem walkHolonomy_concat (U : GroupConnection G Γ) {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) :
    U.walkHolonomy (p.concat h) = U.walkHolonomy p * U.val h := by
  rw [Walk.concat_eq_append, walkHolonomy_append]
  simp

@[simp]
theorem walkHolonomy_reverse (U : GroupConnection G Γ) {u v : V} (p : G.Walk u v) :
    U.walkHolonomy p.reverse = (U.walkHolonomy p)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, walkHolonomy_append, walkHolonomy_cons, walkHolonomy_nil,
      mul_one, ih, val_symm U h, walkHolonomy_cons, mul_inv_rev]

@[simp]
theorem walkHolonomy_trivialConnection {u v : V} (p : G.Walk u v) :
    (trivialConnection G Γ).walkHolonomy p = 1 := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Applying a gauge transformation `g` multiplies the holonomy of a walk from `u` to `v` on the
left by `g u` and on the right by `(g v)⁻¹`. -/
theorem walkHolonomy_gaugeTransform (g : V → Γ) (U : GroupConnection G Γ)
    {u v : V} (p : G.Walk u v) :
    (gaugeTransform g U).walkHolonomy p = g u * U.walkHolonomy p * (g v)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkHolonomy_cons, gaugeTransform_val, ih]
    group

/-- On a closed walk based at `v`, a gauge transformation conjugates the loop monodromy by
`g v`. -/
theorem walkHolonomy_gaugeTransform_closed (g : V → Γ) (U : GroupConnection G Γ)
    {v : V} (l : G.Walk v v) :
    (gaugeTransform g U).walkHolonomy l = g v * U.walkHolonomy l * (g v)⁻¹ :=
  walkHolonomy_gaugeTransform g U l

/-! ### Monodromy classification theorem -/

/-- On a connected graph, two connections are gauge equivalent if and only if their loop monodromy
representations at a fixed basepoint `v₀` are globally conjugate by a single element `γ : Γ`. -/
theorem gaugeEquivalent_iff_monodromy_conj
    (hconn : G.Connected) (v₀ : V) (U₁ U₂ : GroupConnection G Γ) :
    GaugeEquivalent U₁ U₂ ↔
      ∃ γ : Γ, ∀ l : G.Walk v₀ v₀,
        U₂.walkHolonomy l = γ * U₁.walkHolonomy l * γ⁻¹ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g v₀, fun l ↦ walkHolonomy_gaugeTransform_closed g U₁ l⟩
  · rintro ⟨γ, hγ⟩
    let p : ∀ v : V, G.Walk v₀ v := fun v ↦ (hconn v₀ v).some
    refine ⟨fun v ↦ (U₂.walkHolonomy (p v))⁻¹ * γ * U₁.walkHolonomy (p v), ?_⟩
    ext u v h
    have hloop := hγ ((p u).append (Walk.cons h (p v).reverse))
    simp only [walkHolonomy_append, walkHolonomy_cons, walkHolonomy_reverse] at hloop
    simp only [gaugeTransform_val]
    have hval :
        U₂.val h =
          (U₂.walkHolonomy (p u))⁻¹ *
            (U₂.walkHolonomy (p u) * (U₂.val h * (U₂.walkHolonomy (p v))⁻¹)) *
            U₂.walkHolonomy (p v) := by
      group
    rw [hval, hloop]
    group

/-! ### Flatness and finite support -/

/-- A connection `U` is flat along a closed walk `l` if its holonomy around `l` is `1`. -/
def IsFlatOnWalk (U : GroupConnection G Γ) {v : V} (l : G.Walk v v) : Prop :=
  U.walkHolonomy l = 1

theorem isFlatOnWalk_def {v : V} :
    (IsFlatOnWalk (G := G) (Γ := Γ) (v := v)) =
      fun U l ↦ U.walkHolonomy l = 1 := by
  rfl

@[simp]
theorem isFlatOnWalk_iff (U : GroupConnection G Γ) {v : V} (l : G.Walk v v) :
    U.IsFlatOnWalk l ↔ U.walkHolonomy l = 1 := by
  rfl

theorem isFlatOnWalk_gaugeTransform_iff (g : V → Γ) (U : GroupConnection G Γ)
    {v : V} (l : G.Walk v v) :
    (gaugeTransform g U).IsFlatOnWalk l ↔ U.IsFlatOnWalk l := by
  simp only [isFlatOnWalk_iff, walkHolonomy_gaugeTransform_closed]
  constructor
  · intro h
    have h1 := congrArg (fun x ↦ (g v)⁻¹ * x * g v) h
    simpa [mul_assoc] using h1
  · intro h
    simp [h]

theorem GaugeEquivalent.isFlatOnWalk_iff {U₁ U₂ : GroupConnection G Γ}
    (h : GaugeEquivalent U₁ U₂) {v : V} (l : G.Walk v v) :
    U₁.IsFlatOnWalk l ↔ U₂.IsFlatOnWalk l := by
  rcases h with ⟨g, rfl⟩
  exact (isFlatOnWalk_gaugeTransform_iff g U₁ l).symm

/-- A connection `U` is flat if its holonomy around every closed walk is `1`. -/
def IsFlat (U : GroupConnection G Γ) : Prop :=
  ∀ ⦃v : V⦄ (l : G.Walk v v), U.walkHolonomy l = 1

theorem isFlat_def :
    (IsFlat (G := G) (Γ := Γ)) =
      fun U ↦ ∀ ⦃v : V⦄ (l : G.Walk v v), U.walkHolonomy l = 1 := by
  rfl

@[simp]
theorem isFlat_iff (U : GroupConnection G Γ) :
    U.IsFlat ↔ ∀ ⦃v : V⦄ (l : G.Walk v v), U.walkHolonomy l = 1 := by
  rfl

theorem isFlat_trivialConnection : (trivialConnection G Γ).IsFlat := by
  intro v l
  exact walkHolonomy_trivialConnection l

theorem isFlat_gaugeTransform_iff (g : V → Γ) (U : GroupConnection G Γ) :
    (gaugeTransform g U).IsFlat ↔ U.IsFlat := by
  constructor
  · intro h v l
    exact (isFlatOnWalk_gaugeTransform_iff g U l).mp (h l)
  · intro h v l
    exact (isFlatOnWalk_gaugeTransform_iff g U l).mpr (h l)

theorem GaugeEquivalent.isFlat_iff {U₁ U₂ : GroupConnection G Γ}
    (h : GaugeEquivalent U₁ U₂) : U₁.IsFlat ↔ U₂.IsFlat := by
  rcases h with ⟨g, rfl⟩
  exact (isFlat_gaugeTransform_iff g U₁).symm

/-- On a connected graph, a connection is flat if and only if it is gauge equivalent to the
trivial connection. -/
theorem isFlat_iff_gaugeEquivalent_trivial (hconn : G.Connected)
    (U : GroupConnection G Γ) :
    U.IsFlat ↔ GaugeEquivalent U (trivialConnection G Γ) := by
  constructor
  · intro hflat
    obtain ⟨v₀⟩ := hconn.nonempty
    rw [gaugeEquivalent_iff_monodromy_conj hconn v₀ U (trivialConnection G Γ)]
    refine ⟨1, fun l ↦ ?_⟩
    simp [hflat l]
  · intro hge
    exact hge.isFlat_iff.mpr isFlat_trivialConnection

/-- On a connected graph, flatness reduces to trivial monodromy at a single basepoint `v₀`. -/
theorem isFlat_iff_basepoint (hconn : G.Connected) (v₀ : V)
    (U : GroupConnection G Γ) :
    U.IsFlat ↔ ∀ l : G.Walk v₀ v₀, U.walkHolonomy l = 1 := by
  constructor
  · intro hflat l
    exact hflat l
  · intro hv₀
    rw [isFlat_iff_gaugeEquivalent_trivial hconn,
      gaugeEquivalent_iff_monodromy_conj hconn v₀ U (trivialConnection G Γ)]
    refine ⟨1, fun l ↦ ?_⟩
    simp [hv₀ l]

/-- A connection `U` has finite support if there is a finite set `S` of vertices such that `U` is
trivial on every edge having neither endpoint in `S`. -/
def HasFiniteSupport (U : GroupConnection G Γ) : Prop :=
  ∃ S : Finset V, ∀ ⦃u v : V⦄ (h : G.Adj u v), u ∉ S → v ∉ S → U.val h = 1

theorem hasFiniteSupport_def :
    (HasFiniteSupport (G := G) (Γ := Γ)) =
      fun U ↦ ∃ S : Finset V, ∀ ⦃u v : V⦄ (h : G.Adj u v), u ∉ S → v ∉ S → U.val h = 1 := by
  rfl

@[simp]
theorem hasFiniteSupport_iff (U : GroupConnection G Γ) :
    U.HasFiniteSupport ↔
      ∃ S : Finset V, ∀ ⦃u v : V⦄ (h : G.Adj u v), u ∉ S → v ∉ S → U.val h = 1 := by
  rfl

theorem hasFiniteSupport_trivialConnection :
    (trivialConnection G Γ).HasFiniteSupport :=
  ⟨∅, fun _ _ _ _ _ ↦ rfl⟩

theorem hasFiniteSupport_of_finite [Finite V] (U : GroupConnection G Γ) :
    U.HasFiniteSupport := by
  cases nonempty_fintype V
  exact ⟨Finset.univ, fun _ _ _ hu _ ↦ absurd (Finset.mem_univ _) hu⟩

/-- Applying a finitely supported gauge transformation preserves finite support of a connection. -/
theorem hasFiniteSupport_gaugeTransform {U : GroupConnection G Γ}
    (hU : U.HasFiniteSupport) {g : V → Γ} (hg : ∃ T : Finset V, ∀ v ∉ T, g v = 1) :
    (gaugeTransform g U).HasFiniteSupport := by
  classical
  rcases hU with ⟨S, hS⟩
  rcases hg with ⟨T, hT⟩
  refine ⟨S ∪ T, fun u v h hu hv ↦ ?_⟩
  have huS : u ∉ S := fun hu' ↦ hu (Finset.mem_union_left T hu')
  have hvS : v ∉ S := fun hv' ↦ hv (Finset.mem_union_left T hv')
  have huT : u ∉ T := fun hu' ↦ hu (Finset.mem_union_right S hu')
  have hvT : v ∉ T := fun hv' ↦ hv (Finset.mem_union_right S hv')
  simp [hS h huS hvS, hT u huT, hT v hvT]

end GroupConnection

end Basic

/-! ### Concrete non-vacuity examples on the 4-cycle -/

section Cycle4Examples

private lemma cycleGraph4_adj_01 : (cycleGraph 4).Adj 0 1 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph4_adj_12 : (cycleGraph 4).Adj 1 2 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph4_adj_23 : (cycleGraph 4).Adj 2 3 := by
  rw [cycleGraph_adj]; decide

private lemma cycleGraph4_adj_30 : (cycleGraph 4).Adj 3 0 := by
  rw [cycleGraph_adj]; decide

/-- The fundamental closed walk `0 → 1 → 2 → 3 → 0` around the 4-cycle `cycleGraph 4`. -/
def cycle4FundamentalWalk : (cycleGraph 4).Walk 0 0 :=
  Walk.cons cycleGraph4_adj_01
    (Walk.cons cycleGraph4_adj_12
      (Walk.cons cycleGraph4_adj_23
        (Walk.cons cycleGraph4_adj_30 Walk.nil)))

theorem cycle4FundamentalWalk_def :
    cycle4FundamentalWalk =
      Walk.cons (v := (1 : Fin 4)) (by rw [cycleGraph_adj]; decide)
        (Walk.cons (v := (2 : Fin 4)) (by rw [cycleGraph_adj]; decide)
          (Walk.cons (v := (3 : Fin 4)) (by rw [cycleGraph_adj]; decide)
            (Walk.cons (by rw [cycleGraph_adj]; decide) Walk.nil))) := by
  rfl

/-- A `ℤˣ`-valued connection on `cycleGraph 4` assigning `-1` to the edge `{3, 0}` and `1` to all
other edges. -/
def cycle4SignFlipConnection : GroupConnection (cycleGraph 4) ℤˣ where
  val {u v} _ := if (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then (-1 : ℤˣ) else 1
  symm {u v} _ := by
    have hiff : ((v = 3 ∧ u = 0) ∨ (v = 0 ∧ u = 3)) ↔ ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)) := by
      tauto
    simp only [hiff]
    split_ifs <;> simp

theorem cycle4SignFlipConnection_def :
    cycle4SignFlipConnection =
      ⟨fun {u v} _ ↦ if (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then (-1 : ℤˣ) else 1,
        fun {u v} _ ↦ by
          have hiff :
              ((v = 3 ∧ u = 0) ∨ (v = 0 ∧ u = 3)) ↔ ((u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)) := by
            tauto
          simp only [hiff]
          split_ifs <;> simp⟩ := by
  rfl

@[simp]
theorem cycle4SignFlipConnection_val {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    cycle4SignFlipConnection.val h =
      if (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then (-1 : ℤˣ) else 1 := by
  rfl

/-- A nontrivial flat `ℤˣ`-valued connection on `cycleGraph 4`, obtained from the trivial
connection by an elementary gauge transformation at vertex `0`. -/
def cycle4FlatGaugeConnection : GroupConnection (cycleGraph 4) ℤˣ :=
  GroupConnection.gaugeTransform
    (GroupConnection.elementaryGauge (0 : Fin 4) (-1 : ℤˣ))
    (trivialConnection (cycleGraph 4) ℤˣ)

theorem cycle4FlatGaugeConnection_def :
    cycle4FlatGaugeConnection =
      GroupConnection.gaugeTransform
        (GroupConnection.elementaryGauge (0 : Fin 4) (-1 : ℤˣ))
        (trivialConnection (cycleGraph 4) ℤˣ) := by
  rfl

@[simp]
theorem cycle4FlatGaugeConnection_val {u v : Fin 4} (h : (cycleGraph 4).Adj u v) :
    cycle4FlatGaugeConnection.val h =
      GroupConnection.elementaryGauge (0 : Fin 4) (-1 : ℤˣ) u *
        (GroupConnection.elementaryGauge (0 : Fin 4) (-1 : ℤˣ) v)⁻¹ := by
  simp [cycle4FlatGaugeConnection_def]

/-- `cycle4FlatGaugeConnection` is flat yet distinct from the trivial connection. -/
theorem cycle4FlatGaugeConnection_isFlat_and_ne_trivial :
    cycle4FlatGaugeConnection.IsFlat ∧
      cycle4FlatGaugeConnection ≠ trivialConnection (cycleGraph 4) ℤˣ := by
  refine ⟨?_, ?_⟩
  · rw [cycle4FlatGaugeConnection_def, GroupConnection.isFlat_gaugeTransform_iff]
    exact GroupConnection.isFlat_trivialConnection
  · intro heq
    have hval := congrArg (fun U ↦ U.val cycleGraph4_adj_01) heq
    have h01 : cycle4FlatGaugeConnection.val cycleGraph4_adj_01 = -1 := by
      simp [cycle4FlatGaugeConnection_val]
    rw [h01, trivialConnection_val] at hval
    exact (by decide : (-1 : ℤˣ) ≠ 1) hval

/-- The monodromy of `cycle4SignFlipConnection` around the 4-cycle is `-1`. -/
theorem cycle4SignFlipConnection_monodromy :
    cycle4SignFlipConnection.walkHolonomy cycle4FundamentalWalk = -1 := by
  simp [cycle4FundamentalWalk_def]

/-- `cycle4SignFlipConnection` is not flat on the 4-cycle. -/
theorem cycle4SignFlipConnection_not_isFlat :
    ¬ cycle4SignFlipConnection.IsFlat := by
  intro hflat
  have h1 : cycle4SignFlipConnection.walkHolonomy cycle4FundamentalWalk = 1 :=
    hflat cycle4FundamentalWalk
  rw [cycle4SignFlipConnection_monodromy] at h1
  exact (by decide : (-1 : ℤˣ) ≠ 1) h1

/-- The trivial connection and `cycle4SignFlipConnection` on `cycleGraph 4` are not gauge
equivalent. -/
theorem not_gaugeEquivalent_trivial_cycle4SignFlip :
    ¬ GroupConnection.GaugeEquivalent
        (trivialConnection (cycleGraph 4) ℤˣ) cycle4SignFlipConnection := by
  intro hge
  have hflat : cycle4SignFlipConnection.IsFlat :=
    hge.isFlat_iff.mp GroupConnection.isFlat_trivialConnection
  exact cycle4SignFlipConnection_not_isFlat hflat

end Cycle4Examples

end SimpleGraph
