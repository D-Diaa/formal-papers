module

public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.Algebra.Homology.SquareZero

/-!
# Differential-Module Homotopy and the Calculus of Linear Contractions

This module develops differential-module homotopy between linear maps of modules equipped with
endomorphisms and the algebraic calculus of weak and special contractions
(`TauCeti.LinearContraction` and `TauCeti.LinearSpecialContraction`), building directly on
`TauCeti.Algebra.Homology.Contraction.Linear.Basic` and `TauCeti.Algebra.Homology.SquareZero`.

## Main declarations

* `LinearMap.AreDiffHomotopic`: differential homotopy `∃ s, f - g = dN ∘ₗ s + s ∘ₗ dM` between
  `R`-linear maps relative to endomorphisms `(dM, dN)`.
* `LinearMap.AreDiffHomotopic.equivalence`: differential homotopy is an equivalence relation on
  `M →ₗ[R] N`, compatible with addition, negation, subtraction, scalar multiplication, and
  intertwining pre- and post-composition.
* `LinearMap.AreDiffHomotopic.homologyMap_eq`: differentially homotopic chain maps between
  square-zero differential modules over a ring induce identical maps on `LinearMap.homology`.
* `TauCeti.LinearContraction.toHomologyEquiv` and
  `TauCeti.LinearSpecialContraction.toHomologyEquiv`: the `R`-linear homology isomorphism
  `dM.homology hdM ≃ₗ[R] dN.homology (c.dN_comp_dN_eq_zero hdM)` induced by any contraction of a
  square-zero differential module, with forward map `H(proj)` and inverse `H(incl)`.
* `TauCeti.LinearContraction.trans` and `TauCeti.LinearSpecialContraction.trans`: associative
  unital vertical composition of contractions and of special contractions (preserving the three
  annihilation side conditions directly without re-normalization).
* `TauCeti.LinearContraction.prod` and `TauCeti.LinearSpecialContraction.prod`: direct products of
  contractions and special contractions on `(M × M', dM.prodMap dM')`.
* `TauCeti.LinearSpecialContraction.ofLinearEquiv` and `TauCeti.LinearContraction.ofLinearEquiv`:
  special and weak contractions `(e, e.symm, 0)` induced by equivariant linear equivalences.
* `TauCeti.LinearContraction.dual` and `TauCeti.LinearSpecialContraction.dual`: transpose
  contractions `(proj.dualMap, incl.dualMap, homotopy.dualMap)` on `Module.Dual` over a commutative
  ring.
* Concrete `[Nontrivial]` witnesses on `ℤ`-modules separating `LinearMap.AreDiffHomotopic` and
  separating weak `LinearContraction` data (`h ∘ₗ h ≠ 0`) from `LinearSpecialContraction`.
-/

public section

universe uR uL uM uN uP uQ

namespace LinearMap

section Semiring

variable {R : Type uR} {L : Type uL} {M : Type uM} {N : Type uN} {P : Type uP}
  [Semiring R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Two `R`-linear maps `f, g : M →ₗ[R] N` are differentially homotopic relative to endomorphisms
`dM : Module.End R M` and `dN : Module.End R N` if `f - g = dN ∘ₗ s + s ∘ₗ dM` for some `R`-linear
homotopy `s : M →ₗ[R] N`. -/
def AreDiffHomotopic (dM : Module.End R M) (dN : Module.End R N) (f g : M →ₗ[R] N) : Prop :=
  ∃ s : M →ₗ[R] N, f - g = dN ∘ₗ s + s ∘ₗ dM

/-- Definitional equation unfolding `LinearMap.AreDiffHomotopic`. -/
theorem areDiffHomotopic_def (dM : Module.End R M) (dN : Module.End R N) (f g : M →ₗ[R] N) :
    AreDiffHomotopic dM dN f g = ∃ s : M →ₗ[R] N, f - g = dN ∘ₗ s + s ∘ₗ dM :=
  (rfl)

/-- Unfolded characterization of `LinearMap.AreDiffHomotopic`. -/
theorem areDiffHomotopic_iff {dM : Module.End R M} {dN : Module.End R N} {f g : M →ₗ[R] N} :
    AreDiffHomotopic dM dN f g ↔ ∃ s : M →ₗ[R] N, f - g = dN ∘ₗ s + s ∘ₗ dM :=
  (Iff.rfl)

/-- Every linear map is differentially homotopic to itself via the zero homotopy. -/
@[refl, simp]
theorem AreDiffHomotopic.refl {dM : Module.End R M} {dN : Module.End R N} (f : M →ₗ[R] N) :
    AreDiffHomotopic dM dN f f :=
  ⟨0, by simp⟩

/-- Differential homotopy is symmetric, negating the homotopy witness. -/
@[symm]
theorem AreDiffHomotopic.symm {dM : Module.End R M} {dN : Module.End R N} {f g : M →ₗ[R] N}
    (h : AreDiffHomotopic dM dN f g) : AreDiffHomotopic dM dN g f := by
  obtain ⟨s, hs⟩ := h
  refine ⟨-s, ?_⟩
  rw [comp_neg, neg_comp, ← neg_add, ← hs, neg_sub]

/-- Differential homotopy is transitive, adding the homotopy witnesses. -/
@[trans]
theorem AreDiffHomotopic.trans {dM : Module.End R M} {dN : Module.End R N} {f g k : M →ₗ[R] N}
    (h₁ : AreDiffHomotopic dM dN f g) (h₂ : AreDiffHomotopic dM dN g k) :
    AreDiffHomotopic dM dN f k := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  refine ⟨s₁ + s₂, ?_⟩
  calc
    f - k = (f - g) + (g - k) := by abel
    _ = (dN ∘ₗ s₁ + s₁ ∘ₗ dM) + (dN ∘ₗ s₂ + s₂ ∘ₗ dM) := by rw [hs₁, hs₂]
    _ = dN ∘ₗ (s₁ + s₂) + (s₁ + s₂) ∘ₗ dM := by
      rw [comp_add, add_comp]
      abel

/-- Differential homotopy relative to `(dM, dN)` is an equivalence relation on `M →ₗ[R] N`. -/
theorem AreDiffHomotopic.equivalence (dM : Module.End R M) (dN : Module.End R N) :
    Equivalence (AreDiffHomotopic dM dN) :=
  ⟨AreDiffHomotopic.refl, AreDiffHomotopic.symm, AreDiffHomotopic.trans⟩

/-- The setoid of `R`-linear maps `M →ₗ[R] N` modulo differential homotopy relative to
`(dM, dN)`. -/
def diffHomotopySetoid (dM : Module.End R M) (dN : Module.End R N) : Setoid (M →ₗ[R] N) where
  r := AreDiffHomotopic dM dN
  iseqv := AreDiffHomotopic.equivalence dM dN

/-- Differential homotopy is preserved under addition of linear maps. -/
theorem AreDiffHomotopic.add {dM : Module.End R M} {dN : Module.End R N}
    {f₁ g₁ f₂ g₂ : M →ₗ[R] N} (h₁ : AreDiffHomotopic dM dN f₁ g₁)
    (h₂ : AreDiffHomotopic dM dN f₂ g₂) :
    AreDiffHomotopic dM dN (f₁ + f₂) (g₁ + g₂) := by
  obtain ⟨s₁, hs₁⟩ := h₁
  obtain ⟨s₂, hs₂⟩ := h₂
  refine ⟨s₁ + s₂, ?_⟩
  calc
    (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by abel
    _ = (dN ∘ₗ s₁ + s₁ ∘ₗ dM) + (dN ∘ₗ s₂ + s₂ ∘ₗ dM) := by rw [hs₁, hs₂]
    _ = dN ∘ₗ (s₁ + s₂) + (s₁ + s₂) ∘ₗ dM := by
      rw [comp_add, add_comp]
      abel

/-- Differential homotopy is preserved under negation of linear maps. -/
theorem AreDiffHomotopic.neg {dM : Module.End R M} {dN : Module.End R N} {f g : M →ₗ[R] N}
    (h : AreDiffHomotopic dM dN f g) :
    AreDiffHomotopic dM dN (-f) (-g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨-s, ?_⟩
  calc
    -f - -g = -(f - g) := by abel
    _ = -(dN ∘ₗ s + s ∘ₗ dM) := by rw [hs]
    _ = dN ∘ₗ (-s) + (-s) ∘ₗ dM := by
      rw [comp_neg, neg_comp, neg_add]

/-- Differential homotopy is preserved under subtraction of linear maps. -/
theorem AreDiffHomotopic.sub {dM : Module.End R M} {dN : Module.End R N}
    {f₁ g₁ f₂ g₂ : M →ₗ[R] N} (h₁ : AreDiffHomotopic dM dN f₁ g₁)
    (h₂ : AreDiffHomotopic dM dN f₂ g₂) :
    AreDiffHomotopic dM dN (f₁ - f₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Postcomposition with an intertwining linear map `u : N →ₗ[R] P` (`u ∘ₗ dN = dP ∘ₗ u`) preserves
differential homotopy. -/
theorem AreDiffHomotopic.comp_left {dM : Module.End R M} {dN : Module.End R N}
    {dP : Module.End R P} {u : N →ₗ[R] P} {f g : M →ₗ[R] N}
    (hu : u ∘ₗ dN = dP ∘ₗ u) (h : AreDiffHomotopic dM dN f g) :
    AreDiffHomotopic dM dP (u ∘ₗ f) (u ∘ₗ g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨u ∘ₗ s, ?_⟩
  calc
    u ∘ₗ f - u ∘ₗ g = u ∘ₗ (f - g) := by rw [← comp_sub]
    _ = u ∘ₗ (dN ∘ₗ s + s ∘ₗ dM) := by rw [hs]
    _ = (u ∘ₗ dN) ∘ₗ s + (u ∘ₗ s) ∘ₗ dM := by
      rw [comp_add, comp_assoc, comp_assoc]
    _ = dP ∘ₗ (u ∘ₗ s) + (u ∘ₗ s) ∘ₗ dM := by
      rw [hu, comp_assoc]

/-- Precomposition with an intertwining linear map `v : L →ₗ[R] M` (`dM ∘ₗ v = v ∘ₗ dL`) preserves
differential homotopy. -/
theorem AreDiffHomotopic.comp_right {dL : Module.End R L} {dM : Module.End R M}
    {dN : Module.End R N} {v : L →ₗ[R] M} {f g : M →ₗ[R] N}
    (hv : dM ∘ₗ v = v ∘ₗ dL) (h : AreDiffHomotopic dM dN f g) :
    AreDiffHomotopic dL dN (f ∘ₗ v) (g ∘ₗ v) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s ∘ₗ v, ?_⟩
  calc
    f ∘ₗ v - g ∘ₗ v = (f - g) ∘ₗ v := by rw [← sub_comp]
    _ = (dN ∘ₗ s + s ∘ₗ dM) ∘ₗ v := by rw [hs]
    _ = dN ∘ₗ (s ∘ₗ v) + s ∘ₗ (dM ∘ₗ v) := by
      rw [add_comp, comp_assoc, comp_assoc]
    _ = dN ∘ₗ (s ∘ₗ v) + (s ∘ₗ v) ∘ₗ dL := by
      rw [hv, comp_assoc]

end Semiring

section CommSemiring

variable {R : Type uR} {M : Type uM} {N : Type uN} [CommSemiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Scalar multiplication preserves differential homotopy over a commutative semiring. -/
theorem AreDiffHomotopic.smul {dM : Module.End R M} {dN : Module.End R N} {f g : M →ₗ[R] N}
    (r : R) (h : AreDiffHomotopic dM dN f g) :
    AreDiffHomotopic dM dN (r • f) (r • g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨r • s, ?_⟩
  rw [← smul_sub, hs, smul_add, comp_smul, smul_comp]

end CommSemiring

section Ring

variable {R : Type uR} {M : Type uM} {N : Type uN} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Differentially homotopic chain maps between square-zero differential modules over a ring induce
equal maps on `LinearMap.homology`. -/
theorem AreDiffHomotopic.homologyMap_eq {dM : Module.End R M} {dN : Module.End R N}
    {f g : M →ₗ[R] N} (hdM : dM ∘ₗ dM = 0) (hdN : dN ∘ₗ dN = 0)
    (hf : f ∘ₗ dM = dN ∘ₗ f) (hg : g ∘ₗ dM = dN ∘ₗ g)
    (hfg : AreDiffHomotopic dM dN f g) :
    homologyMap f hdM hdN hf = homologyMap g hdM hdN hg := by
  obtain ⟨s, hs⟩ := hfg
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [homologyMap_mk, Submodule.Quotient.eq, mem_boundariesInKer, Submodule.coe_sub]
  refine ⟨s z.1, ?_⟩
  have hz : dM z.1 = 0 := mem_ker.mp z.2
  have hsub : f z.1 - g z.1 = dN (s z.1) + s (dM z.1) := by
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, comp_apply] using congr($hs z.1)
  rw [hz, map_zero, add_zero] at hsub
  exact hsub.symm

end Ring

end LinearMap

namespace TauCeti

namespace LinearContraction

section Semiring

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} {Q : Type uQ}
  [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- In any contraction `(incl, proj, homotopy)` of `(M, dM)` onto `(N, dN)`, the identity on `M` is
differentially homotopic to the idempotent `incl ∘ₗ proj` via `homotopy`. -/
theorem areDiffHomotopic_id_incl_comp_proj {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) :
    LinearMap.AreDiffHomotopic dM dM LinearMap.id (c.incl ∘ₗ c.proj) :=
  ⟨c.homotopy, c.dM_comp_homotopy_add_homotopy_comp_dM.symm⟩

/-- The identity contraction `(id, id, 0)` of `(M, dM)` onto itself. -/
def refl (dM : Module.End R M) : LinearContraction dM dM where
  incl := LinearMap.id
  proj := LinearMap.id
  homotopy := 0
  dM_comp_incl := by simp
  proj_comp_dM := by simp
  proj_comp_incl := by simp
  dM_comp_homotopy_add_homotopy_comp_dM := by simp

/-- The inclusion of the identity linear contraction on `(M, dM)` is `LinearMap.id`. -/
@[simp, grind =]
theorem refl_incl (dM : Module.End R M) : (refl dM).incl = LinearMap.id :=
  (rfl)

/-- The projection of the identity linear contraction on `(M, dM)` is `LinearMap.id`. -/
@[simp, grind =]
theorem refl_proj (dM : Module.End R M) : (refl dM).proj = LinearMap.id :=
  (rfl)

/-- The homotopy of the identity linear contraction on `(M, dM)` is `0`. -/
@[simp, grind =]
theorem refl_homotopy (dM : Module.End R M) : (refl dM).homotopy = 0 :=
  (rfl)

/-- Vertical composition of contractions: if `c₁` contracts `(M, dM)` onto `(N, dN)` and `c₂`
contracts `(N, dN)` onto `(P, dP)`, then `c₁.trans c₂` contracts `(M, dM)` onto `(P, dP)` with
inclusion `c₁.incl ∘ₗ c₂.incl`, projection `c₂.proj ∘ₗ c₁.proj`, and homotopy
`c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj`. -/
def trans {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP) :
    LinearContraction dM dP where
  incl := c₁.incl ∘ₗ c₂.incl
  proj := c₂.proj ∘ₗ c₁.proj
  homotopy := c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj
  dM_comp_incl := by
    rw [c₁.dM_comp_incl_assoc, LinearMap.comp_assoc, c₂.dM_comp_incl]
  proj_comp_dM := by
    rw [LinearMap.comp_assoc, c₁.proj_comp_dM, ← LinearMap.comp_assoc, c₂.proj_comp_dM,
      LinearMap.comp_assoc]
  proj_comp_incl := by
    rw [LinearMap.comp_assoc, c₁.proj_comp_incl_assoc, c₂.proj_comp_incl]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    have hmid :
        dM ∘ₗ (c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj) +
            (c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj) ∘ₗ dM =
          c₁.incl ∘ₗ (dN ∘ₗ c₂.homotopy + c₂.homotopy ∘ₗ dN) ∘ₗ c₁.proj := by
      rw [c₁.dM_comp_incl_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, c₁.proj_comp_dM,
        LinearMap.add_comp, LinearMap.comp_add]
      simp only [LinearMap.comp_assoc]
    calc
      dM ∘ₗ (c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj) +
          (c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj) ∘ₗ dM
        = (dM ∘ₗ c₁.homotopy + c₁.homotopy ∘ₗ dM) +
            (dM ∘ₗ (c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj) +
              (c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj) ∘ₗ dM) := by
          rw [LinearMap.comp_add, LinearMap.add_comp]
          abel
      _ = (LinearMap.id - c₁.incl ∘ₗ c₁.proj) +
            c₁.incl ∘ₗ (LinearMap.id - c₂.incl ∘ₗ c₂.proj) ∘ₗ c₁.proj := by
          rw [c₁.dM_comp_homotopy_add_homotopy_comp_dM, hmid,
            c₂.dM_comp_homotopy_add_homotopy_comp_dM]
      _ = LinearMap.id - (c₁.incl ∘ₗ c₂.incl) ∘ₗ (c₂.proj ∘ₗ c₁.proj) := by
          rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub]
          simp only [LinearMap.comp_assoc]
          abel

/-- The inclusion of the vertical composite `c₁.trans c₂` is `c₁.incl ∘ₗ c₂.incl`. -/
@[simp, grind =]
theorem trans_incl {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP) :
    (c₁.trans c₂).incl = c₁.incl ∘ₗ c₂.incl :=
  (rfl)

/-- The projection of the vertical composite `c₁.trans c₂` is `c₂.proj ∘ₗ c₁.proj`. -/
@[simp, grind =]
theorem trans_proj {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP) :
    (c₁.trans c₂).proj = c₂.proj ∘ₗ c₁.proj :=
  (rfl)

/-- The homotopy of the vertical composite `c₁.trans c₂` is
`c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj`. -/
@[simp, grind =]
theorem trans_homotopy {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP) :
    (c₁.trans c₂).homotopy = c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj :=
  (rfl)

/-- Vertical composition of contractions is associative across composable triples. -/
theorem trans_assoc {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    {dQ : Module.End R Q} (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP)
    (c₃ : LinearContraction dP dQ) :
    (c₁.trans c₂).trans c₃ = c₁.trans (c₂.trans c₃) := by
  ext : 1 <;> simp [LinearMap.comp_assoc, LinearMap.add_comp, LinearMap.comp_add, add_assoc]

/-- Left identity law for vertical composition of contractions. -/
@[simp, grind =]
theorem refl_trans {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN) :
    (refl dM).trans c = c := by
  ext : 1 <;> simp

/-- Right identity law for vertical composition of contractions. -/
@[simp, grind =]
theorem trans_refl {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.trans (refl dN) = c := by
  ext : 1 <;> simp

/-- Direct product of contractions `(c.incl.prodMap c'.incl, c.proj.prodMap c'.proj,
c.homotopy.prodMap c'.homotopy)` on `(M × M', dM.prodMap dM')`. -/
def prod {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'} {dN' : Module.End R N'}
    (c : LinearContraction dM dN) (c' : LinearContraction dM' dN') :
    LinearContraction (dM.prodMap dM') (dN.prodMap dN') where
  incl := c.incl.prodMap c'.incl
  proj := c.proj.prodMap c'.proj
  homotopy := c.homotopy.prodMap c'.homotopy
  dM_comp_incl := by rw [LinearMap.prodMap_comp, c.dM_comp_incl, c'.dM_comp_incl,
    LinearMap.prodMap_comp]
  proj_comp_dM := by rw [LinearMap.prodMap_comp, c.proj_comp_dM, c'.proj_comp_dM,
    LinearMap.prodMap_comp]
  proj_comp_incl := by rw [LinearMap.prodMap_comp, c.proj_comp_incl, c'.proj_comp_incl,
    LinearMap.prodMap_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext
      (congr($(c.dM_comp_homotopy_add_homotopy_comp_dM) x.1))
      (congr($(c'.dM_comp_homotopy_add_homotopy_comp_dM) x.2))

/-- The inclusion of the direct product `c.prod c'` is `c.incl.prodMap c'.incl`. -/
@[simp, grind =]
theorem prod_incl {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'} {dN' : Module.End R N'}
    (c : LinearContraction dM dN) (c' : LinearContraction dM' dN') :
    (c.prod c').incl = c.incl.prodMap c'.incl :=
  (rfl)

/-- The projection of the direct product `c.prod c'` is `c.proj.prodMap c'.proj`. -/
@[simp, grind =]
theorem prod_proj {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'} {dN' : Module.End R N'}
    (c : LinearContraction dM dN) (c' : LinearContraction dM' dN') :
    (c.prod c').proj = c.proj.prodMap c'.proj :=
  (rfl)

/-- The homotopy of the direct product `c.prod c'` is `c.homotopy.prodMap c'.homotopy`. -/
@[simp, grind =]
theorem prod_homotopy {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
    [Module R N'] {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'}
    {dN' : Module.End R N'} (c : LinearContraction dM dN) (c' : LinearContraction dM' dN') :
    (c.prod c').homotopy = c.homotopy.prodMap c'.homotopy :=
  (rfl)

/-- An equivariant `R`-linear equivalence `e : N ≃ₗ[R] M` (`dM ∘ₗ e = e ∘ₗ dN`) induces a
contraction `(e, e.symm, 0)` of `(M, dM)` onto `(N, dN)`. -/
def ofLinearEquiv {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    LinearContraction dM dN where
  incl := e.toLinearMap
  proj := e.symm.toLinearMap
  homotopy := 0
  dM_comp_incl := he
  proj_comp_dM := by
    refine LinearMap.ext fun x ↦ ?_
    apply e.injective
    simpa using congr($he (e.symm x))
  proj_comp_incl := e.symm_comp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    simp [e.comp_symm]

/-- The inclusion of `ofLinearEquiv e he` is `e.toLinearMap`. -/
@[simp, grind =]
theorem ofLinearEquiv_incl {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).incl = e.toLinearMap :=
  (rfl)

/-- The projection of `ofLinearEquiv e he` is `e.symm.toLinearMap`. -/
@[simp, grind =]
theorem ofLinearEquiv_proj {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).proj = e.symm.toLinearMap :=
  (rfl)

/-- The homotopy of `ofLinearEquiv e he` is `0`. -/
@[simp, grind =]
theorem ofLinearEquiv_homotopy {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).homotopy = 0 :=
  (rfl)

/-- The identity linear equivalence induces the identity linear contraction. -/
@[simp, grind =]
theorem ofLinearEquiv_refl (dM : Module.End R M) :
    ofLinearEquiv (LinearEquiv.refl R M) (by simp) = refl dM := by
  ext : 1 <;> rfl

end Semiring

section Ring

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Every contraction `c : LinearContraction dM dN` of a square-zero differential module `(M, dM)`
over a ring induces an `R`-linear homology isomorphism `dM.homology hdM ≃ₗ[R] dN.homology ...`
with forward map `LinearMap.homologyMap c.proj` and inverse `LinearMap.homologyMap c.incl`. -/
noncomputable def toHomologyEquiv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    dM.homology hdM ≃ₗ[R] dN.homology (c.dN_comp_dN_eq_zero hdM) :=
  LinearEquiv.ofLinearMap
    (LinearMap.homologyMap c.proj hdM (c.dN_comp_dN_eq_zero hdM) c.proj_comp_dM)
    (LinearMap.homologyMap c.incl (c.dN_comp_dN_eq_zero hdM) hdM c.dM_comp_incl.symm)
    (by
      rw [LinearMap.homologyMap_comp_homologyMap]
      convert LinearMap.homologyMap_id dN (c.dN_comp_dN_eq_zero hdM)
      exact c.proj_comp_incl)
    (by
      rw [LinearMap.homologyMap_comp_homologyMap]
      have hid :
          LinearMap.homologyMap (c.incl ∘ₗ c.proj) hdM hdM
            (by rw [LinearMap.comp_assoc, c.proj_comp_dM, ← LinearMap.comp_assoc,
              ← c.dM_comp_incl, LinearMap.comp_assoc]) =
          LinearMap.homologyMap LinearMap.id hdM hdM (by simp) :=
        c.areDiffHomotopic_id_incl_comp_proj.symm.homologyMap_eq hdM hdM _ _
      exact hid.trans (LinearMap.homologyMap_id dM hdM))

/-- Underlying linear map of `c.toHomologyEquiv hdM` as `LinearMap.homologyMap c.proj`. -/
theorem toHomologyEquiv_def {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    (c.toHomologyEquiv hdM).toLinearMap =
      LinearMap.homologyMap c.proj hdM (c.dN_comp_dN_eq_zero hdM) c.proj_comp_dM := by
  simp [toHomologyEquiv]

/-- Forward linear map of `c.toHomologyEquiv hdM` is `LinearMap.homologyMap c.proj`. -/
@[simp, grind =]
theorem toHomologyEquiv_toLinearMap {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    (c.toHomologyEquiv hdM).toLinearMap =
      LinearMap.homologyMap c.proj hdM (c.dN_comp_dN_eq_zero hdM) c.proj_comp_dM := by
  simp [toHomologyEquiv]

/-- Inverse linear map of `c.toHomologyEquiv hdM` is `LinearMap.homologyMap c.incl`. -/
@[simp, grind =]
theorem toHomologyEquiv_symm_toLinearMap {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    (c.toHomologyEquiv hdM).symm.toLinearMap =
      LinearMap.homologyMap c.incl (c.dN_comp_dN_eq_zero hdM) hdM c.dM_comp_incl.symm := by
  simp [toHomologyEquiv]

/-- Action of `c.toHomologyEquiv hdM` on a cycle class `Submodule.Quotient.mk z`. -/
@[simp, grind =]
theorem toHomologyEquiv_apply_mk {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) (z : LinearMap.ker dM) :
    c.toHomologyEquiv hdM (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨c.proj z.1, LinearMap.map_mem_ker_of_comp_eq c.proj c.proj_comp_dM z.2⟩ := by
  simp [toHomologyEquiv]

/-- Action of `(c.toHomologyEquiv hdM).symm` on a cycle class `Submodule.Quotient.mk w`. -/
@[simp, grind =]
theorem toHomologyEquiv_symm_apply_mk {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) (w : LinearMap.ker dN) :
    (c.toHomologyEquiv hdM).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨c.incl w.1, LinearMap.map_mem_ker_of_comp_eq c.incl c.dM_comp_incl.symm w.2⟩ := by
  simp [toHomologyEquiv]

/-- Evaluation of `toHomologyEquiv` on a cycle class `dM.homologyπ hdM z`. -/
theorem toHomologyEquiv_apply_homologyπ {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) (z : LinearMap.ker dM) :
    c.toHomologyEquiv hdM (dM.homologyπ hdM z) =
      dN.homologyπ (c.dN_comp_dN_eq_zero hdM)
        ⟨c.proj z.1, LinearMap.map_mem_ker_of_comp_eq c.proj c.proj_comp_dM z.2⟩ := by
  simp

/-- Evaluation of `(toHomologyEquiv).symm` on a cycle class `dN.homologyπ _ w`. -/
theorem toHomologyEquiv_symm_apply_homologyπ {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearContraction dM dN) (hdM : dM ∘ₗ dM = 0) (w : LinearMap.ker dN) :
    (c.toHomologyEquiv hdM).symm (dN.homologyπ (c.dN_comp_dN_eq_zero hdM) w) =
      dM.homologyπ hdM
        ⟨c.incl w.1, LinearMap.map_mem_ker_of_comp_eq c.incl c.dM_comp_incl.symm w.2⟩ := by
  simp

/-- The identity contraction induces the identity linear equivalence on homology. -/
@[simp, grind =]
theorem toHomologyEquiv_refl {dM : Module.End R M} (hdM : dM ∘ₗ dM = 0) :
    (refl dM).toHomologyEquiv hdM = LinearEquiv.refl R (dM.homology hdM) := by
  apply LinearEquiv.toLinearMap_injective
  simp

/-- Vertical composition of contractions induces composition of homology equivalences. -/
theorem toHomologyEquiv_trans {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP) (hdM : dM ∘ₗ dM = 0) :
    (c₁.trans c₂).toHomologyEquiv hdM =
      (c₁.toHomologyEquiv hdM).trans (c₂.toHomologyEquiv (c₁.dN_comp_dN_eq_zero hdM)) := by
  apply LinearEquiv.toLinearMap_injective
  rw [toHomologyEquiv_toLinearMap, LinearEquiv.coe_trans, toHomologyEquiv_toLinearMap,
    toHomologyEquiv_toLinearMap]
  exact LinearMap.homologyMap_comp c₂.proj c₁.proj hdM (c₁.dN_comp_dN_eq_zero hdM)
    ((c₁.trans c₂).dN_comp_dN_eq_zero hdM) c₁.proj_comp_dM c₂.proj_comp_dM

end Ring

section Dual

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Linear dual of a contraction over a commutative ring: if `(incl, proj, homotopy)` contracts
`(M, dM)` onto `(N, dN)`, then `(proj.dualMap, incl.dualMap, homotopy.dualMap)` contracts
`(Module.Dual R M, dM.dualMap)` onto `(Module.Dual R N, dN.dualMap)`. -/
def dual {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN) :
    LinearContraction dM.dualMap dN.dualMap where
  incl := c.proj.dualMap
  proj := c.incl.dualMap
  homotopy := c.homotopy.dualMap
  dM_comp_incl := by
    change dM.dualMap.comp c.proj.dualMap = c.proj.dualMap.comp dN.dualMap
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap, c.proj_comp_dM]
  proj_comp_dM := by
    change c.incl.dualMap.comp dM.dualMap = dN.dualMap.comp c.incl.dualMap
    rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap, c.dM_comp_incl]
  proj_comp_incl := by
    change c.incl.dualMap.comp c.proj.dualMap = LinearMap.id
    rw [LinearMap.dualMap_comp_dualMap, c.proj_comp_incl, LinearMap.dualMap_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    have hx := congr($(c.dM_comp_homotopy_add_homotopy_comp_dM) x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at hx
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.dualMap_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    calc
      φ (c.homotopy (dM x)) + φ (dM (c.homotopy x))
        = φ (dM (c.homotopy x) + c.homotopy (dM x)) := by rw [← map_add, add_comm]
      _ = φ (x - c.incl (c.proj x)) := by rw [hx]
      _ = φ x - φ (c.incl (c.proj x)) := map_sub φ _ _

/-- The inclusion of the dual contraction `c.dual` is `c.proj.dualMap`. -/
@[simp, grind =]
theorem dual_incl {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.dual.incl = c.proj.dualMap :=
  (rfl)

/-- The projection of the dual contraction `c.dual` is `c.incl.dualMap`. -/
@[simp, grind =]
theorem dual_proj {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.dual.proj = c.incl.dualMap :=
  (rfl)

/-- The homotopy of the dual contraction `c.dual` is `c.homotopy.dualMap`. -/
@[simp, grind =]
theorem dual_homotopy {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN) :
    c.dual.homotopy = c.homotopy.dualMap :=
  (rfl)

/-- Dualizing the identity linear contraction yields the identity contraction on the dual. -/
@[simp, grind =]
theorem dual_refl (dM : Module.End R M) : (refl dM).dual = refl dM.dualMap := by
  ext : 1
  · exact LinearMap.dualMap_id
  · exact LinearMap.dualMap_id
  · refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp

/-- Dualization preserves vertical composition of contractions covariantly. -/
theorem dual_trans {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearContraction dM dN) (c₂ : LinearContraction dN dP) :
    (c₁.trans c₂).dual = c₁.dual.trans c₂.dual := by
  ext : 1
  · rfl
  · rfl
  · refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp

end Dual

end LinearContraction

namespace LinearSpecialContraction

section Semiring

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} {Q : Type uQ}
  [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- The underlying weak contraction of `LinearSpecialContraction.refl dM` is
`LinearContraction.refl dM`. -/
@[simp, grind =]
theorem toLinearContraction_refl (dM : Module.End R M) :
    (refl dM).toLinearContraction = LinearContraction.refl dM := by
  ext : 1 <;> simp

/-- Vertical composition of special contractions: the composite contraction formula directly
preserves all three annihilation side conditions without further normalization. -/
def trans {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearSpecialContraction dM dN) (c₂ : LinearSpecialContraction dN dP) :
    LinearSpecialContraction dM dP where
  __ := c₁.toLinearContraction.trans c₂.toLinearContraction
  homotopy_comp_incl := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  proj_comp_homotopy := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  homotopy_comp_homotopy := by
    refine LinearMap.ext fun x ↦ ?_
    simp

/-- The underlying weak contraction of `c₁.trans c₂` is
`c₁.toLinearContraction.trans c₂.toLinearContraction`. -/
@[simp, grind =]
theorem toLinearContraction_trans {dM : Module.End R M} {dN : Module.End R N}
    {dP : Module.End R P} (c₁ : LinearSpecialContraction dM dN)
    (c₂ : LinearSpecialContraction dN dP) :
    (c₁.trans c₂).toLinearContraction = c₁.toLinearContraction.trans c₂.toLinearContraction :=
  (rfl)

/-- The inclusion of the vertical composite `c₁.trans c₂` is `c₁.incl ∘ₗ c₂.incl`. -/
@[grind =]
theorem trans_incl {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearSpecialContraction dM dN) (c₂ : LinearSpecialContraction dN dP) :
    (c₁.trans c₂).incl = c₁.incl ∘ₗ c₂.incl :=
  (rfl)

/-- The projection of the vertical composite `c₁.trans c₂` is `c₂.proj ∘ₗ c₁.proj`. -/
@[grind =]
theorem trans_proj {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearSpecialContraction dM dN) (c₂ : LinearSpecialContraction dN dP) :
    (c₁.trans c₂).proj = c₂.proj ∘ₗ c₁.proj :=
  (rfl)

/-- The homotopy of the vertical composite `c₁.trans c₂` is
`c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj`. -/
@[grind =]
theorem trans_homotopy {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearSpecialContraction dM dN) (c₂ : LinearSpecialContraction dN dP) :
    (c₁.trans c₂).homotopy = c₁.homotopy + c₁.incl ∘ₗ c₂.homotopy ∘ₗ c₁.proj :=
  (rfl)

/-- Vertical composition of special contractions is associative across composable triples. -/
theorem trans_assoc {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    {dQ : Module.End R Q} (c₁ : LinearSpecialContraction dM dN)
    (c₂ : LinearSpecialContraction dN dP) (c₃ : LinearSpecialContraction dP dQ) :
    (c₁.trans c₂).trans c₃ = c₁.trans (c₂.trans c₃) := by
  ext : 1 <;> simp [LinearMap.comp_assoc, LinearMap.add_comp, LinearMap.comp_add, add_assoc]

/-- Left identity law for vertical composition of special contractions. -/
@[simp, grind =]
theorem refl_trans {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) : (refl dM).trans c = c := by
  ext : 1 <;> simp

/-- Right identity law for vertical composition of special contractions. -/
@[simp, grind =]
theorem trans_refl {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) : c.trans (refl dN) = c := by
  ext : 1 <;> simp

/-- Direct product of special contractions `(c.incl.prodMap c'.incl, c.proj.prodMap c'.proj,
c.homotopy.prodMap c'.homotopy)` on `(M × M', dM.prodMap dM')`. -/
def prod {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'} {dN' : Module.End R N'}
    (c : LinearSpecialContraction dM dN) (c' : LinearSpecialContraction dM' dN') :
    LinearSpecialContraction (dM.prodMap dM') (dN.prodMap dN') where
  __ := c.toLinearContraction.prod c'.toLinearContraction
  homotopy_comp_incl := by
    rw [LinearContraction.prod_homotopy, LinearContraction.prod_incl, LinearMap.prodMap_comp,
      c.homotopy_comp_incl, c'.homotopy_comp_incl, LinearMap.prodMap_zero]
  proj_comp_homotopy := by
    rw [LinearContraction.prod_proj, LinearContraction.prod_homotopy, LinearMap.prodMap_comp,
      c.proj_comp_homotopy, c'.proj_comp_homotopy, LinearMap.prodMap_zero]
  homotopy_comp_homotopy := by
    rw [LinearContraction.prod_homotopy, LinearMap.prodMap_comp,
      c.homotopy_comp_homotopy, c'.homotopy_comp_homotopy, LinearMap.prodMap_zero]

/-- The underlying weak contraction of `c.prod c'` is
`c.toLinearContraction.prod c'.toLinearContraction`. -/
@[simp, grind =]
theorem toLinearContraction_prod {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {dM : Module.End R M} {dN : Module.End R N}
    {dM' : Module.End R M'} {dN' : Module.End R N'} (c : LinearSpecialContraction dM dN)
    (c' : LinearSpecialContraction dM' dN') :
    (c.prod c').toLinearContraction = c.toLinearContraction.prod c'.toLinearContraction :=
  (rfl)

/-- The inclusion of the direct product `c.prod c'` is `c.incl.prodMap c'.incl`. -/
@[grind =]
theorem prod_incl {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'} {dN' : Module.End R N'}
    (c : LinearSpecialContraction dM dN) (c' : LinearSpecialContraction dM' dN') :
    (c.prod c').incl = c.incl.prodMap c'.incl :=
  (rfl)

/-- The projection of the direct product `c.prod c'` is `c.proj.prodMap c'.proj`. -/
@[grind =]
theorem prod_proj {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'} {dN' : Module.End R N'}
    (c : LinearSpecialContraction dM dN) (c' : LinearSpecialContraction dM' dN') :
    (c.prod c').proj = c.proj.prodMap c'.proj :=
  (rfl)

/-- The homotopy of the direct product `c.prod c'` is `c.homotopy.prodMap c'.homotopy`. -/
@[grind =]
theorem prod_homotopy {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
    [Module R N'] {dM : Module.End R M} {dN : Module.End R N} {dM' : Module.End R M'}
    {dN' : Module.End R N'} (c : LinearSpecialContraction dM dN)
    (c' : LinearSpecialContraction dM' dN') :
    (c.prod c').homotopy = c.homotopy.prodMap c'.homotopy :=
  (rfl)

/-- An equivariant `R`-linear equivalence `e : N ≃ₗ[R] M` (`dM ∘ₗ e = e ∘ₗ dN`) induces a special
contraction `(e, e.symm, 0)` of `(M, dM)` onto `(N, dN)`. -/
def ofLinearEquiv {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    LinearSpecialContraction dM dN where
  __ := LinearContraction.ofLinearEquiv e he
  homotopy_comp_incl := by simp
  proj_comp_homotopy := by simp
  homotopy_comp_homotopy := by simp

/-- The underlying weak contraction of `LinearSpecialContraction.ofLinearEquiv e he` is
`LinearContraction.ofLinearEquiv e he`. -/
@[simp, grind =]
theorem toLinearContraction_ofLinearEquiv {dM : Module.End R M} {dN : Module.End R N}
    (e : N ≃ₗ[R] M) (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).toLinearContraction = LinearContraction.ofLinearEquiv e he :=
  (rfl)

/-- The inclusion of `LinearSpecialContraction.ofLinearEquiv e he` is `e.toLinearMap`. -/
@[grind =]
theorem ofLinearEquiv_incl {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).incl = e.toLinearMap :=
  (rfl)

/-- The projection of `LinearSpecialContraction.ofLinearEquiv e he` is `e.symm.toLinearMap`. -/
@[grind =]
theorem ofLinearEquiv_proj {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).proj = e.symm.toLinearMap :=
  (rfl)

/-- The homotopy of `LinearSpecialContraction.ofLinearEquiv e he` is `0`. -/
@[grind =]
theorem ofLinearEquiv_homotopy {dM : Module.End R M} {dN : Module.End R N} (e : N ≃ₗ[R] M)
    (he : dM ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ dN) :
    (ofLinearEquiv e he).homotopy = 0 :=
  (rfl)

/-- The identity linear equivalence induces the identity special linear contraction. -/
@[simp, grind =]
theorem ofLinearEquiv_refl (dM : Module.End R M) :
    ofLinearEquiv (LinearEquiv.refl R M) (by simp) = refl dM := by
  ext : 1 <;> simp

end Semiring

section Ring

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Homology equivalence `dM.homology hdM ≃ₗ[R] dN.homology ...` induced by a special
contraction. -/
noncomputable def toHomologyEquiv {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    dM.homology hdM ≃ₗ[R] dN.homology (c.dN_comp_dN_eq_zero hdM) :=
  c.toLinearContraction.toHomologyEquiv hdM

/-- Definitional expansion of `LinearSpecialContraction.toHomologyEquiv` via
`LinearContraction.toHomologyEquiv`. -/
theorem toHomologyEquiv_def {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    c.toHomologyEquiv hdM = c.toLinearContraction.toHomologyEquiv hdM :=
  (rfl)

/-- Forward linear map of `c.toHomologyEquiv hdM` is `LinearMap.homologyMap c.proj`. -/
@[simp, grind =]
theorem toHomologyEquiv_toLinearMap {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    (c.toHomologyEquiv hdM).toLinearMap =
      LinearMap.homologyMap c.proj hdM (c.dN_comp_dN_eq_zero hdM) c.proj_comp_dM := by
  simp [toHomologyEquiv_def]

/-- Inverse linear map of `c.toHomologyEquiv hdM` is `LinearMap.homologyMap c.incl`. -/
@[simp, grind =]
theorem toHomologyEquiv_symm_toLinearMap {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) :
    (c.toHomologyEquiv hdM).symm.toLinearMap =
      LinearMap.homologyMap c.incl (c.dN_comp_dN_eq_zero hdM) hdM c.dM_comp_incl.symm := by
  simp [toHomologyEquiv_def]

/-- Action of `c.toHomologyEquiv hdM` on a cycle class `Submodule.Quotient.mk z`. -/
@[simp, grind =]
theorem toHomologyEquiv_apply_mk {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) (z : LinearMap.ker dM) :
    c.toHomologyEquiv hdM (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨c.proj z.1, LinearMap.map_mem_ker_of_comp_eq c.proj c.proj_comp_dM z.2⟩ := by
  simp [toHomologyEquiv_def]

/-- Action of `(c.toHomologyEquiv hdM).symm` on a cycle class `Submodule.Quotient.mk w`. -/
@[simp, grind =]
theorem toHomologyEquiv_symm_apply_mk {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) (w : LinearMap.ker dN) :
    (c.toHomologyEquiv hdM).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨c.incl w.1, LinearMap.map_mem_ker_of_comp_eq c.incl c.dM_comp_incl.symm w.2⟩ := by
  simp [toHomologyEquiv_def]

/-- Evaluation of `LinearSpecialContraction.toHomologyEquiv` on `dM.homologyπ hdM z`. -/
theorem toHomologyEquiv_apply_homologyπ {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) (z : LinearMap.ker dM) :
    c.toHomologyEquiv hdM (dM.homologyπ hdM z) =
      dN.homologyπ (c.dN_comp_dN_eq_zero hdM)
        ⟨c.proj z.1, LinearMap.map_mem_ker_of_comp_eq c.proj c.proj_comp_dM z.2⟩ := by
  simp

/-- Evaluation of `(LinearSpecialContraction.toHomologyEquiv).symm` on `dN.homologyπ _ w`. -/
theorem toHomologyEquiv_symm_apply_homologyπ {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (hdM : dM ∘ₗ dM = 0) (w : LinearMap.ker dN) :
    (c.toHomologyEquiv hdM).symm (dN.homologyπ (c.dN_comp_dN_eq_zero hdM) w) =
      dM.homologyπ hdM
        ⟨c.incl w.1, LinearMap.map_mem_ker_of_comp_eq c.incl c.dM_comp_incl.symm w.2⟩ := by
  simp

/-- The identity special contraction induces the identity linear equivalence on homology. -/
@[simp, grind =]
theorem toHomologyEquiv_refl {dM : Module.End R M} (hdM : dM ∘ₗ dM = 0) :
    (refl dM).toHomologyEquiv hdM = LinearEquiv.refl R (dM.homology hdM) := by
  rw [toHomologyEquiv_def, toLinearContraction_refl, LinearContraction.toHomologyEquiv_refl]

/-- Vertical composition of special contractions induces composition of homology equivalences. -/
theorem toHomologyEquiv_trans {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearSpecialContraction dM dN) (c₂ : LinearSpecialContraction dN dP)
    (hdM : dM ∘ₗ dM = 0) :
    (c₁.trans c₂).toHomologyEquiv hdM =
      (c₁.toHomologyEquiv hdM).trans (c₂.toHomologyEquiv (c₁.dN_comp_dN_eq_zero hdM)) :=
  LinearContraction.toHomologyEquiv_trans c₁.toLinearContraction c₂.toLinearContraction hdM

end Ring

section Dual

variable {R : Type uR} {M : Type uM} {N : Type uN} {P : Type uP} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Linear dual of a special contraction over a commutative ring: transpose maps reverse
composition order and therefore preserve all three annihilation side conditions. -/
def dual {dM : Module.End R M} {dN : Module.End R N} (c : LinearSpecialContraction dM dN) :
    LinearSpecialContraction dM.dualMap dN.dualMap where
  __ := c.toLinearContraction.dual
  homotopy_comp_incl := by
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp
  proj_comp_homotopy := by
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp
  homotopy_comp_homotopy := by
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp

/-- The underlying weak contraction of `c.dual` is `c.toLinearContraction.dual`. -/
@[simp, grind =]
theorem toLinearContraction_dual {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) :
    c.dual.toLinearContraction = c.toLinearContraction.dual :=
  (rfl)

/-- The inclusion of the dual special contraction `c.dual` is `c.proj.dualMap`. -/
@[grind =]
theorem dual_incl {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) : c.dual.incl = c.proj.dualMap :=
  (rfl)

/-- The projection of the dual special contraction `c.dual` is `c.incl.dualMap`. -/
@[grind =]
theorem dual_proj {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) : c.dual.proj = c.incl.dualMap :=
  (rfl)

/-- The homotopy of the dual special contraction `c.dual` is `c.homotopy.dualMap`. -/
@[grind =]
theorem dual_homotopy {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) : c.dual.homotopy = c.homotopy.dualMap :=
  (rfl)

/-- Dualizing the identity special linear contraction yields the identity special contraction on
the dual. -/
@[simp, grind =]
theorem dual_refl (dM : Module.End R M) : (refl dM).dual = refl dM.dualMap := by
  ext : 1
  · simp
  · simp
  · refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp

/-- Dualization preserves vertical composition of special contractions covariantly. -/
theorem dual_trans {dM : Module.End R M} {dN : Module.End R N} {dP : Module.End R P}
    (c₁ : LinearSpecialContraction dM dN) (c₂ : LinearSpecialContraction dN dP) :
    (c₁.trans c₂).dual = c₁.dual.trans c₂.dual := by
  ext : 1
  · rfl
  · rfl
  · refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
    simp

end Dual

/-! ### Active Nontrivial Witnesses -/

section Witnesses

/-- Square-zero differential `(a, b) ↦ (0, a)` on the nontrivial `ℤ`-module `ℤ × ℤ`. -/
def intPairDiff : Module.End ℤ (ℤ × ℤ) :=
  (0 : ℤ × ℤ →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ)

/-- Pointwise evaluation formula `intPairDiff (a, b) = (0, a)`. -/
@[simp, grind =]
theorem intPairDiff_apply (x : ℤ × ℤ) : intPairDiff x = (0, x.1) :=
  (rfl)

/-- `intPairDiff` squares to zero. -/
theorem intPairDiff_sq_zero : intPairDiff ∘ₗ intPairDiff = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  exact Prod.ext (by simp) (by simp)

/-- Contracting homotopy `(a, b) ↦ (b, 0)` for `intPairDiff` on `ℤ × ℤ`. -/
def intPairHomotopy : Module.End ℤ (ℤ × ℤ) :=
  (LinearMap.snd ℤ ℤ ℤ).prod 0

/-- Pointwise evaluation formula `intPairHomotopy (a, b) = (b, 0)`. -/
@[simp, grind =]
theorem intPairHomotopy_apply (x : ℤ × ℤ) : intPairHomotopy x = (x.2, 0) :=
  (rfl)

/-- Concrete nontrivial `LinearSpecialContraction` on `(ℤ × ℤ) × ℤ` onto `ℤ` with nonzero
differential and nonzero homotopy. -/
def intTripleSpecialContraction :
    LinearSpecialContraction (intPairDiff.prodMap (0 : Module.End ℤ ℤ)) (0 : Module.End ℤ ℤ) where
  incl := LinearMap.inr ℤ (ℤ × ℤ) ℤ
  proj := LinearMap.snd ℤ (ℤ × ℤ) ℤ
  homotopy := intPairHomotopy.prodMap 0
  dM_comp_incl := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  proj_comp_dM := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  proj_comp_incl := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  homotopy_comp_incl := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  proj_comp_homotopy := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  homotopy_comp_homotopy := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)

/-- `intTripleSpecialContraction` has both a nonzero differential and a nonzero homotopy on the
nontrivial carrier `(ℤ × ℤ) × ℤ`. -/
theorem intTripleSpecialContraction_nontrivial :
    intPairDiff.prodMap (0 : Module.End ℤ ℤ) ≠ 0 ∧
      intTripleSpecialContraction.homotopy ≠ 0 := by
  refine ⟨fun hd ↦ ?_, fun hh ↦ ?_⟩
  · have h1 := congr($hd ((1, 0), 0))
    simp at h1
  · have h2 := congr($hh ((0, 1), 0))
    simp [intTripleSpecialContraction] at h2

/-- Weak contraction of `((ℤ × ℤ) × ℤ, intPairDiff.prodMap 0)` onto `(ℤ, 0)` with unnormalized
homotopy `((a, b), c) ↦ ((b, c), 0)`, whose square sends `((0, 0), 1)` to `((1, 0), 0) ≠ 0`. -/
def intTripleWeakContraction :
    LinearContraction (intPairDiff.prodMap (0 : Module.End ℤ ℤ)) (0 : Module.End ℤ ℤ) where
  incl := LinearMap.inr ℤ (ℤ × ℤ) ℤ
  proj := LinearMap.snd ℤ (ℤ × ℤ) ℤ
  homotopy :=
    (((LinearMap.snd ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) ℤ).prod
      (LinearMap.snd ℤ (ℤ × ℤ) ℤ)).prod 0)
  dM_comp_incl := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  proj_comp_dM := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  proj_comp_incl := by
    refine LinearMap.ext fun x ↦ ?_
    simp
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)

/-- `LinearContraction` is strictly weaker than `LinearSpecialContraction`:
`intTripleWeakContraction` satisfies all contraction axioms, yet `h ∘ₗ h ≠ 0`. -/
theorem intTripleWeakContraction_homotopy_sq_ne_zero :
    intTripleWeakContraction.homotopy ∘ₗ intTripleWeakContraction.homotopy ≠ 0 := by
  intro hsq
  have h := congr($hsq ((0, 0), 1))
  simp [intTripleWeakContraction] at h

/-- Positive nontrivial witness for `LinearMap.AreDiffHomotopic`: on `(ℤ × ℤ, intPairDiff)`, the
distinct maps `LinearMap.id` and `0` are differentially homotopic. -/
theorem areDiffHomotopic_id_zero_intPairDiff :
    (LinearMap.id : Module.End ℤ (ℤ × ℤ)) ≠ 0 ∧
      LinearMap.AreDiffHomotopic intPairDiff intPairDiff LinearMap.id 0 := by
  refine ⟨fun hid ↦ ?_, ⟨intPairHomotopy, ?_⟩⟩
  · have h := congr($hid (1, 0))
    simp at h
  · refine LinearMap.ext fun x ↦ ?_
    exact Prod.ext (by simp) (by simp)

/-- Negative nontrivial witness for `LinearMap.AreDiffHomotopic`: on `(ℤ, 0)`, the chain maps
`LinearMap.id` and `0` are not differentially homotopic because their induced homology maps
differ. -/
theorem not_areDiffHomotopic_id_zero_int :
    ¬ LinearMap.AreDiffHomotopic (0 : Module.End ℤ ℤ) (0 : Module.End ℤ ℤ) LinearMap.id 0 := by
  rintro ⟨s, hs⟩
  have h := congr($hs 1)
  simp at h

end Witnesses

end LinearSpecialContraction

end TauCeti
