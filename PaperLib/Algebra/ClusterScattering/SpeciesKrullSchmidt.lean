module

public import PaperLib.Algebra.ClusterScattering.SpeciesHomology

/-!
# Krull–Schmidt Decomposition, Happel–Ringel Lemma, and Rigid Bound

This module establishes the representation-theoretic structural pillars for finite-dimensional
representations of an acyclic $\mathbb{F}_2$-species:
- Fitting's Lemma (`fittingIso`) and local endomorphism rings of indecomposable representations;
- Krull–Schmidt existence, direct-summand exchange, and uniqueness (`exists_indec_decomp`,
  `krullSchmidt_exchange`, `krullSchmidt_unique`);
- The Happel–Ringel mono/epi lemma (`happelRingel_mono_or_epi`) for indecomposables with
  $\mathrm{Ext}^1(Y, X) = 0$;
- Division-ring endomorphism algebras of rigid indecomposables, directedness (acyclicity of
  nonzero morphisms) for rigid pairwise non-isomorphic families, $\mathbb{Z}$-linear independence
  of their dimension vectors, and the cardinality bound $r + |Q| \le n$ (`card_rigid_add_card_le`).

## Main declarations

- `TauCeti.SpeciesRep.RepHom.IsIso`, `TauCeti.SpeciesRep.RepHom.IsIso.toRepIso`,
  `TauCeti.SpeciesRep.RepIso.shearLower`, `TauCeti.SpeciesRep.RepIso.shearUpper`,
  `TauCeti.SpeciesRep.exists_iso_of_block_topLeft_isIso`: isomorphism characterization and
  direct-sum block-shear cancellation.
- `TauCeti.SpeciesRep.fittingKer`, `TauCeti.SpeciesRep.fittingIm`,
  `TauCeti.SpeciesRep.fittingIso`, `TauCeti.SpeciesRep.fittingRestrIm`,
  `TauCeti.SpeciesRep.fittingRestrIm_isIso`: Fitting decomposition of finite-dimensional
  endomorphisms.
- `TauCeti.SpeciesRep.IsIndec`, `TauCeti.SpeciesRep.IsIndec.end_isIso_or_nilpotent`,
  `TauCeti.SpeciesRep.IsIndec.end_not_isIso_add`, `TauCeti.SpeciesRep.exists_indec_decomp`,
  `TauCeti.SpeciesRep.krullSchmidt_exchange`,
  `TauCeti.SpeciesRep.exists_iso_of_indec_directSummand`,
  `TauCeti.SpeciesRep.krullSchmidt_unique`: local endomorphism rings and Krull–Schmidt theorem.
- `TauCeti.SpeciesRep.happelRingel_mono_or_epi`, `TauCeti.SpeciesRep.IsIndec.end_isIso_of_ne_zero`,
  `TauCeti.SpeciesRep.IsIndec.end_exists_leftInv`, `TauCeti.SpeciesRep.HasNonzeroHom`,
  `TauCeti.SpeciesRep.rigid_no_cycle`, `TauCeti.SpeciesRep.exists_sink_of_rigid`,
  `TauCeti.SpeciesRep.rigid_dimVec_linearIndep`, `TauCeti.SpeciesRep.card_rigid_add_card_le`:
  Happel–Ringel lemma, rigid acyclicity, linear independence, and cardinality bound.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### Isomorphisms and Finite-Dimensional Endomorphisms -/

namespace RepHom

variable {U V W : SpeciesRep hB₀}

/-- A morphism is an isomorphism iff it is componentwise bijective. -/
def IsIso (f : RepHom V W) : Prop :=
  f.IsMono ∧ f.IsEpi

/-- Promote `f.IsIso` to a concrete `RepIso` whose `toHom` is definitionally `f`. -/
def IsIso.toRepIso {f : RepHom V W} (hf : f.IsIso) : RepIso V W :=
  RepIso.ofBijective f hf.1 hf.2

@[simp]
theorem IsIso.toRepIso_toHom {f : RepHom V W} (hf : f.IsIso) :
    hf.toRepIso.toHom = f := rfl

/-- A morphism with a two-sided inverse is an isomorphism. -/
theorem isIso_of_inv {f : RepHom V W} {g : RepHom W V}
    (h1 : g.comp f = RepHom.id V) (h2 : f.comp g = RepHom.id W) : f.IsIso := by
  refine ⟨fun i v₁ v₂ hv ↦ ?_, fun i w ↦ ?_⟩
  · have h := congr_arg (g.apply i) hv
    have hl1 : g.apply i (f.apply i v₁) = v₁ := congr_arg (fun φ : RepHom V V ↦ φ.apply i v₁) h1
    have hl2 : g.apply i (f.apply i v₂) = v₂ := congr_arg (fun φ : RepHom V V ↦ φ.apply i v₂) h1
    rw [hl1, hl2] at h
    exact h
  · refine ⟨g.apply i w, ?_⟩
    exact congr_arg (fun φ : RepHom W W ↦ φ.apply i w) h2

/-- Composition of isomorphisms is an isomorphism. -/
theorem IsIso.comp {g : RepHom V W} {f : RepHom U V} (hg : g.IsIso) (hf : f.IsIso) :
    (g.comp f).IsIso :=
  ⟨isMono_comp hg.1 hf.1, isEpi_comp hg.2 hf.2⟩

/-- The identity morphism is an isomorphism. -/
theorem isIso_id (V : SpeciesRep hB₀) : (RepHom.id V).IsIso :=
  ⟨fun _ _ _ h ↦ h, fun _ v ↦ ⟨v, rfl⟩⟩

/-- Between representations of equal dimension vector, `IsMono` and `IsEpi` coincide. -/
theorem isMono_iff_isEpi_of_dimVec_eq {V W : SpeciesRep hB₀} (hdim : V.dimVec = W.dimVec)
    (f : RepHom V W) : f.IsMono ↔ f.IsEpi := by
  constructor
  · intro hm i
    have hfr : Module.finrank (VertexField d i) (V.space i) =
        Module.finrank (VertexField d i) (W.space i) := by
      have hi := congr_fun hdim i
      simp only [dimVec_apply] at hi
      exact Int.ofNat.inj hi
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp (hm i)
  · intro he i
    have hfr : Module.finrank (VertexField d i) (V.space i) =
        Module.finrank (VertexField d i) (W.space i) := by
      have hi := congr_fun hdim i
      simp only [dimVec_apply] at hi
      exact Int.ofNat.inj hi
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr (he i)

/-- An endomorphism of a finite-dimensional representation is monic iff it is epic. -/
theorem end_isMono_iff_isEpi (f : RepHom V V) : f.IsMono ↔ f.IsEpi :=
  isMono_iff_isEpi_of_dimVec_eq rfl f

/-- Every monic endomorphism is an isomorphism. -/
theorem isIso_of_end_isMono {f : RepHom V V} (hm : f.IsMono) : f.IsIso :=
  ⟨hm, (end_isMono_iff_isEpi f).mp hm⟩

/-- Every epic endomorphism is an isomorphism. -/
theorem isIso_of_end_isEpi {f : RepHom V V} (he : f.IsEpi) : f.IsIso :=
  ⟨(end_isMono_iff_isEpi f).mpr he, he⟩

/-- Every left-invertible endomorphism is an isomorphism. -/
theorem isIso_of_end_leftInv {f g : RepHom V V} (h : g.comp f = RepHom.id V) : f.IsIso :=
  isIso_of_end_isMono (isMono_of_comp (h ▸ (isIso_id V).1))

/-- Every right-invertible endomorphism is an isomorphism. -/
theorem isIso_of_end_rightInv {f g : RepHom V V} (h : f.comp g = RepHom.id V) : f.IsIso :=
  isIso_of_end_isEpi (isEpi_of_comp (h ▸ (isIso_id V).2))

/-- Finite sums of morphisms distribute on the left of composition. -/
theorem sum_comp {ι : Type*} (s : Finset ι) (g : ι → RepHom V W) (f : RepHom U V) :
    (∑ t ∈ s, g t).comp f = ∑ t ∈ s, (g t).comp f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comp, ih]

/-- Finite sums of morphisms distribute on the right of composition. -/
theorem comp_sum {ι : Type*} (s : Finset ι) (g : RepHom V W) (f : ι → RepHom U V) :
    g.comp (∑ t ∈ s, f t) = ∑ t ∈ s, g.comp (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, comp_add, ih]

/-- Every iterate of a monic endomorphism is monic. -/
theorem iter_isMono {f : RepHom V V} (hf : f.IsMono) : ∀ k : ℕ, (f.iter k).IsMono
  | 0 => (isIso_id V).1
  | k + 1 => isMono_comp hf (iter_isMono hf k)

/-- If a positive iterate `f.iter k` (`k ≥ 1`) is monic, then `f` is monic. -/
theorem isMono_of_iter_isMono {f : RepHom V V} {k : ℕ} (hk : 1 ≤ k) (h : (f.iter k).IsMono) :
    f.IsMono := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [iter_succ, ← iter_comm] at h
    exact isMono_of_comp h

end RepHom

/-! ### Direct-Sum Isomorphism Helpers -/

section DirectSumIsos

variable {U V W X : SpeciesRep hB₀}

/-- Any two representations of `totalDim = 0` are isomorphic. -/
def RepIso.ofTotalDimZero (hV : V.totalDim = 0) (hW : W.totalDim = 0) : RepIso V W := by
  have hVs := (totalDim_eq_zero_iff V).mp hV
  have hWs := (totalDim_eq_zero_iff W).mp hW
  exact RepIso.ofBijective 0
    (fun i _ _ _ ↦ (hVs i).elim _ _)
    (fun i w ↦ ⟨0, (hWs i).elim _ _⟩)

/-- `V ⊕ W ≅ V` when `W.totalDim = 0`. -/
def RepIso.prodZeroRight (V W : SpeciesRep hB₀) (hW : W.totalDim = 0) :
    RepIso (prodRep V W) V := by
  have hWs := (totalDim_eq_zero_iff W).mp hW
  exact RepIso.ofBijective (prodFst V W)
    (fun i p q h ↦ Prod.ext h ((hWs i).elim _ _))
    (fun i v ↦ ⟨(v, 0), rfl⟩)

/-- `V ⊕ W ≅ W` when `V.totalDim = 0`. -/
def RepIso.prodZeroLeft (V W : SpeciesRep hB₀) (hV : V.totalDim = 0) :
    RepIso (prodRep V W) W := by
  have hVs := (totalDim_eq_zero_iff V).mp hV
  exact RepIso.ofBijective (prodSnd V W)
    (fun i p q h ↦ Prod.ext ((hVs i).elim _ _) h)
    (fun i w ↦ ⟨(0, w), rfl⟩)

/-- Commutativity `V ⊕ W ≅ W ⊕ V`. -/
def RepIso.prodComm (V W : SpeciesRep hB₀) : RepIso (prodRep V W) (prodRep W V) where
  toHom := prodMk (prodSnd V W) (prodFst V W)
  invHom := prodMk (prodSnd W V) (prodFst W V)
  inv_comp := by ext i p; exact Prod.ext rfl rfl
  comp_inv := by ext i p; exact Prod.ext rfl rfl

/-- Congruence of binary direct sums. -/
def RepIso.prodCongr (e₁ : RepIso U V) (e₂ : RepIso W X) :
    RepIso (prodRep U W) (prodRep V X) where
  toHom := prodMk (e₁.toHom.comp (prodFst U W)) (e₂.toHom.comp (prodSnd U W))
  invHom := prodMk (e₁.invHom.comp (prodFst V X)) (e₂.invHom.comp (prodSnd V X))
  inv_comp := by
    ext i p
    refine Prod.ext ?_ ?_
    · exact congr_arg (fun φ : RepHom U U ↦ φ.apply i p.1) e₁.inv_comp
    · exact congr_arg (fun φ : RepHom W W ↦ φ.apply i p.2) e₂.inv_comp
  comp_inv := by
    ext i p
    refine Prod.ext ?_ ?_
    · exact congr_arg (fun φ : RepHom V V ↦ φ.apply i p.1) e₁.comp_inv
    · exact congr_arg (fun φ : RepHom X X ↦ φ.apply i p.2) e₂.comp_inv

/-- Reindexing isomorphism `piRep (F ∘ e) ≅ piRep F`. -/
def RepIso.piEquiv {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (F : ι₂ → SpeciesRep hB₀) (e : ι₁ ≃ ι₂) :
    RepIso (piRep (fun s ↦ F (e s))) (piRep F) :=
  (RepIso.ofBijective (piMk (fun s ↦ piProj F (e s)))
    (fun i v w h ↦ by
      funext t
      rw [← e.apply_symm_apply t]
      exact congr_fun h (e.symm t))
    (fun i w ↦ by
      refine ⟨fun t ↦
        cast (congr_arg (fun a ↦ (F a).space i) (e.apply_symm_apply t)) (w (e.symm t)), ?_⟩
      funext s
      change cast (congr_arg (fun a ↦ (F a).space i) (e.apply_symm_apply (e s)))
        (w (e.symm (e s))) = w s
      have hcast : ∀ (u : ι₁) (heq : e u = e s),
          cast (congr_arg (fun a ↦ (F a).space i) heq) (w u) = w s := by
        intro u heq
        obtain rfl := e.injective heq
        rfl
      exact hcast (e.symm (e s)) (e.apply_symm_apply (e s)))).symm

/-- `piRep F ≅ V` for a singleton `Fin 1` family. -/
def RepIso.piFinOne (V : SpeciesRep hB₀) :
    RepIso (piRep (fun _ : Fin 1 ↦ V)) V where
  toHom := piProj (fun _ : Fin 1 ↦ V) 0
  invHom := piMk (fun _ : Fin 1 ↦ RepHom.id V)
  inv_comp := by
    ext i v
    funext t
    fin_cases t
    rfl
  comp_inv := by ext i v; rfl

/-- `prodRep (piRep F) (piRep G) ≅ piRep (Sum.elim F G)`. -/
def RepIso.prodPi {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (F : ι₁ → SpeciesRep hB₀) (G : ι₂ → SpeciesRep hB₀) :
    RepIso (prodRep (piRep F) (piRep G)) (piRep (Sum.elim F G)) where
  toHom := piMk (fun s ↦ match s with
    | Sum.inl t => (piProj F t).comp (prodFst _ _)
    | Sum.inr t => (piProj G t).comp (prodSnd _ _))
  invHom := prodMk (piMk (fun t ↦ piProj (Sum.elim F G) (Sum.inl t)))
    (piMk (fun t ↦ piProj (Sum.elim F G) (Sum.inr t)))
  inv_comp := by ext i p; exact Prod.ext rfl rfl
  comp_inv := by
    ext i v
    funext s
    cases s <;> rfl

/-- Split off coordinate `t₀` from a `Fin (m + 1)` direct sum. -/
def RepIso.piSplitAt {m : ℕ} (F : Fin (m + 1) → SpeciesRep hB₀) (t₀ : Fin (m + 1)) :
    RepIso (piRep F) (prodRep (F t₀) (piRep (fun u : Fin m ↦ F (t₀.succAbove u)))) := by
  refine RepIso.ofBijective
    (prodMk (piProj F t₀) (piMk (fun u ↦ piProj F (t₀.succAbove u)))) ?_ ?_
  · intro i v w h
    have h0 : v t₀ = w t₀ := (Prod.mk.inj h).1
    have hrest : ∀ u : Fin m, v (t₀.succAbove u) = w (t₀.succAbove u) :=
      fun u ↦ congr_fun (Prod.mk.inj h).2 u
    funext t
    by_cases ht : t = t₀
    · subst ht; exact h0
    · rcases Fin.exists_succAbove_eq ht with ⟨u, rfl⟩
      exact hrest u
  · intro i ⟨x, y⟩
    refine ⟨fun t ↦ if ht : t = t₀ then
        cast (congr_arg (fun a ↦ (F a).space i) ht.symm) x
      else
        cast (congr_arg (fun a ↦ (F a).space i) (Fin.exists_succAbove_eq ht).choose_spec)
          (y (Fin.exists_succAbove_eq ht).choose), ?_⟩
    refine Prod.ext ?_ ?_
    · change (if ht : t₀ = t₀ then _ else _) = x
      simp
    · funext u
      have hne : t₀.succAbove u ≠ t₀ := Fin.succAbove_ne t₀ u
      change (if ht : t₀.succAbove u = t₀ then _ else _) = y u
      simp only [hne, ↓reduceDIte]
      have hcast : ∀ (u' : Fin m) (heq : t₀.succAbove u' = t₀.succAbove u),
          cast (congr_arg (fun a ↦ (F a).space i) heq) (y u') = y u := by
        intro u' heq
        obtain rfl := Fin.succAbove_right_injective heq
        rfl
      exact hcast (Fin.exists_succAbove_eq hne).choose (Fin.exists_succAbove_eq hne).choose_spec

/-- Lower-triangular shear automorphism `(x, y) ↦ (x, y + h x)` on `X ⊕ Y`. -/
def RepIso.shearLower (h : RepHom V W) : RepIso (prodRep V W) (prodRep V W) where
  toHom := prodMk (prodFst V W) (prodSnd V W + h.comp (prodFst V W))
  invHom := prodMk (prodFst V W) (prodSnd V W - h.comp (prodFst V W))
  inv_comp := by
    ext i p
    refine Prod.ext rfl ?_
    change (p.2 + h.apply i p.1) - h.apply i p.1 = p.2
    exact add_sub_cancel_right _ _
  comp_inv := by
    ext i p
    refine Prod.ext rfl ?_
    change (p.2 - h.apply i p.1) + h.apply i p.1 = p.2
    exact sub_add_cancel _ _

/-- Upper-triangular shear automorphism `(x, y) ↦ (x + h y, y)` on `X ⊕ Y`. -/
def RepIso.shearUpper (h : RepHom W V) : RepIso (prodRep V W) (prodRep V W) where
  toHom := prodMk (prodFst V W + h.comp (prodSnd V W)) (prodSnd V W)
  invHom := prodMk (prodFst V W - h.comp (prodSnd V W)) (prodSnd V W)
  inv_comp := by
    ext i p
    refine Prod.ext ?_ rfl
    change (p.1 + h.apply i p.2) - h.apply i p.2 = p.1
    exact add_sub_cancel_right _ _
  comp_inv := by
    ext i p
    refine Prod.ext ?_ rfl
    change (p.1 - h.apply i p.2) + h.apply i p.2 = p.1
    exact sub_add_cancel _ _

/-- If `e : A ⊕ B ≅ C ⊕ D` has an invertible top-left block `A → C`, then `B ≅ D`. -/
theorem exists_iso_of_block_topLeft_isIso {A B C D : SpeciesRep hB₀}
    (e : RepIso (prodRep A B) (prodRep C D))
    (ha : ((prodFst C D).comp (e.toHom.comp (prodInl A B))).IsIso) :
    Nonempty (RepIso B D) := by
  let a : RepHom A C := (prodFst C D).comp (e.toHom.comp (prodInl A B))
  let b : RepHom B C := (prodFst C D).comp (e.toHom.comp (prodInr A B))
  let c : RepHom A D := (prodSnd C D).comp (e.toHom.comp (prodInl A B))
  let aInv : RepHom C A := ha.toRepIso.invHom
  let L : RepIso (prodRep C D) (prodRep C D) := (RepIso.shearLower (c.comp aInv)).symm
  let R : RepIso (prodRep A B) (prodRep A B) := (RepIso.shearUpper (aInv.comp b)).symm
  let Φ : RepIso (prodRep A B) (prodRep C D) := (R.trans e).trans L
  have hΦ_inl : ∀ i x, Φ.toHom.apply i (x, 0) = (a.apply i x, 0) := fun i x ↦ by
    have haa : aInv.apply i (a.apply i x) = x :=
      congr_arg (fun φ : RepHom A A ↦ φ.apply i x) ha.toRepIso.inv_comp
    change ((e.toHom.apply i (x - aInv.apply i (b.apply i 0), 0)).1,
      (e.toHom.apply i (x - aInv.apply i (b.apply i 0), 0)).2 -
        c.apply i (aInv.apply i (e.toHom.apply i (x - aInv.apply i (b.apply i 0), 0)).1)) =
      (a.apply i x, 0)
    simp only [map_zero, sub_zero]
    refine Prod.ext rfl ?_
    change c.apply i x - c.apply i (aInv.apply i (a.apply i x)) = 0
    rw [haa, sub_self]
  have hΦ_inr_fst : ∀ i y, (Φ.toHom.apply i (0, y)).1 = 0 := fun i y ↦ by
    have haa : a.apply i (aInv.apply i (b.apply i y)) = b.apply i y :=
      congr_arg (fun φ : RepHom C C ↦ φ.apply i (b.apply i y)) ha.toRepIso.comp_inv
    change (e.toHom.apply i (0 - aInv.apply i (b.apply i y), y)).1 = 0
    have hsplit : ((0 - aInv.apply i (b.apply i y), y) : (prodRep A B).space i) =
        -((prodInl A B).apply i (aInv.apply i (b.apply i y))) + (prodInr A B).apply i y := by
      refine Prod.ext ?_ ?_
      · change 0 - aInv.apply i (b.apply i y) = -(aInv.apply i (b.apply i y)) + 0
        simp
      · change y = -(0 : B.space i) + y
        simp
    rw [hsplit, map_add, map_neg]
    change -(a.apply i (aInv.apply i (b.apply i y))) + b.apply i y = 0
    rw [haa, neg_add_cancel]
  let u : RepHom B D := (prodSnd C D).comp (Φ.toHom.comp (prodInr A B))
  refine ⟨RepIso.ofBijective u ?_ ?_⟩
  · intro i y₁ y₂ hy
    have hΦy : Φ.toHom.apply i (0, y₁) = Φ.toHom.apply i (0, y₂) :=
      Prod.ext ((hΦ_inr_fst i y₁).trans (hΦ_inr_fst i y₂).symm) hy
    have hinj := (Φ.toLinearEquiv i).injective hΦy
    exact (Prod.mk.inj hinj).2
  · intro i w
    rcases (Φ.toLinearEquiv i).surjective (0, w) with ⟨⟨x, y⟩, hxy⟩
    have hsplit : ((x, y) : (prodRep A B).space i) =
        (prodInl A B).apply i x + (prodInr A B).apply i y := by
      refine Prod.ext ?_ ?_
      · change x = x + 0; simp
      · change y = 0 + y; simp
    rw [hsplit, map_add] at hxy
    have h1 : Φ.toLinearEquiv i ((prodInl A B).apply i x) = (a.apply i x, 0) := hΦ_inl i x
    rw [h1] at hxy
    have h2 : w = u.apply i y := by
      have hsnd := congr_arg Prod.snd hxy
      change (0 : D.space i) + u.apply i y = w at hsnd
      rw [zero_add] at hsnd
      exact hsnd.symm
    exact ⟨y, h2.symm⟩

end DirectSumIsos

/-! ### Fitting's Lemma -/

section Fitting

variable {V : SpeciesRep hB₀}

/-- The kernels of iterates `f.iter k` form an ascending chain at every vertex. -/
theorem ker_iter_mono (f : RepHom V V) (k : ℕ) (i : Fin n) :
    (Subrep.ker (f.iter k)).sub i ≤ (Subrep.ker (f.iter (k + 1))).sub i := by
  intro v hv
  change (f.iter (k + 1)).apply i v = 0
  rw [RepHom.iter_succ, RepHom.comp_apply]
  have hv' : (f.iter k).apply i v = 0 := hv
  rw [hv', map_zero]

/-- The total dimensions of `Subrep.ker (f.iter k)` are nondecreasing in `k`. -/
theorem totalDim_ker_iter_mono (f : RepHom V V) (k : ℕ) :
    (Subrep.ker (f.iter k)).toRep.totalDim ≤ (Subrep.ker (f.iter (k + 1))).toRep.totalDim := by
  simp only [totalDim_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [finrank_zmod_space, finrank_zmod_space]
  exact Nat.mul_le_mul_left _ (Submodule.finrank_mono (ker_iter_mono f k i))

/-- Equality of consecutive iterated-kernel total dimensions implies equality of subreps. -/
theorem ker_iter_eq_of_totalDim_eq (f : RepHom V V) (k : ℕ)
    (h : (Subrep.ker (f.iter k)).toRep.totalDim = (Subrep.ker (f.iter (k + 1))).toRep.totalDim) :
    Subrep.ker (f.iter k) = Subrep.ker (f.iter (k + 1)) := by
  refine Subrep.ext (fun i ↦ Submodule.eq_of_le_of_finrank_eq (ker_iter_mono f k i) ?_)
  have hle : ∀ j : Fin n,
      (d j).toNat * Module.finrank (VertexField d j) ((Subrep.ker (f.iter k)).sub j) ≤
        (d j).toNat * Module.finrank (VertexField d j) ((Subrep.ker (f.iter (k + 1))).sub j) :=
    fun j ↦ Nat.mul_le_mul_left _ (Submodule.finrank_mono (ker_iter_mono f k j))
  have hsum : ∑ j : Fin n,
        (d j).toNat * Module.finrank (VertexField d j) ((Subrep.ker (f.iter k)).sub j) =
      ∑ j : Fin n,
        (d j).toNat * Module.finrank (VertexField d j) ((Subrep.ker (f.iter (k + 1))).sub j) := by
    simp only [totalDim_def, finrank_zmod_space] at h
    exact h
  have heq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum i (Finset.mem_univ i)
  have hdpos : 0 < (d i).toNat := by
    have := hB₀.1 i; omega
  exact Nat.eq_of_mul_eq_mul_left hdpos heq

/-- Once `Subrep.ker (f.iter k)` stabilizes at `k`, it remains constant for all `k + m`. -/
theorem ker_iter_stable (f : RepHom V V) (k : ℕ)
    (hk : Subrep.ker (f.iter k) = Subrep.ker (f.iter (k + 1))) :
    ∀ m : ℕ, Subrep.ker (f.iter (k + m)) = Subrep.ker (f.iter k)
  | 0 => rfl
  | m + 1 => by
    have ih := ker_iter_stable f k hk m
    refine Subrep.ext (fun i ↦ le_antisymm ?_ ?_)
    · intro v hv
      have h1 : f.apply i v ∈ (Subrep.ker (f.iter (k + m))).sub i := by
        change (f.iter (k + m)).apply i (f.apply i v) = 0
        have : (f.iter (k + m)).comp f = f.iter (k + m + 1) := by
          rw [RepHom.iter_comm]; rfl
        have hv' : (f.iter (k + m + 1)).apply i v = 0 := hv
        rw [← this] at hv'
        exact hv'
      rw [ih] at h1
      have h2 : v ∈ (Subrep.ker (f.iter (k + 1))).sub i := by
        change (f.iter (k + 1)).apply i v = 0
        rw [RepHom.iter_succ, ← RepHom.iter_comm]
        exact h1
      rw [← hk] at h2
      exact h2
    · rw [← ih]
      exact ker_iter_mono f (k + m) i

/-- The iterated kernel chain of any endomorphism `f` stabilizes by `V.totalDim`. -/
theorem ker_iter_stabilizes_at_totalDim (f : RepHom V V) (m : ℕ) :
    Subrep.ker (f.iter (V.totalDim + m)) = Subrep.ker (f.iter V.totalDim) := by
  have hex : ∃ k ≤ V.totalDim, Subrep.ker (f.iter k) = Subrep.ker (f.iter (k + 1)) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ k ≤ V.totalDim + 1, k ≤ (Subrep.ker (f.iter k)).toRep.totalDim := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hle := totalDim_ker_iter_mono f k
        have hne : (Subrep.ker (f.iter k)).toRep.totalDim ≠
            (Subrep.ker (f.iter (k + 1))).toRep.totalDim :=
          fun heq ↦ hall k (by omega) (ker_iter_eq_of_totalDim_eq f k heq)
        have hprev := ih (by omega)
        omega
    have hbig := hlt (V.totalDim + 1) le_rfl
    have hbound := (Subrep.ker (f.iter (V.totalDim + 1))).totalDim_le
    omega
  rcases hex with ⟨k, hk, hstab⟩
  have h1 := ker_iter_stable f k hstab (V.totalDim - k)
  have h2 := ker_iter_stable f k hstab (V.totalDim - k + m)
  have he1 : k + (V.totalDim - k) = V.totalDim := Nat.add_sub_cancel' hk
  have he2 : k + (V.totalDim - k + m) = V.totalDim + m := by omega
  rw [he1] at h1
  rw [he2] at h2
  exact h2.trans h1.symm

/-- Fitting kernel subrepresentation $\ker(f^{\dim V})$. -/
def fittingKer (f : RepHom V V) : Subrep V :=
  Subrep.ker (f.iter V.totalDim)

/-- Fitting image subrepresentation $\mathrm{im}(f^{\dim V})$. -/
def fittingIm (f : RepHom V V) : Subrep V :=
  Subrep.im (f.iter V.totalDim)

/-- The Fitting kernel and Fitting image intersect trivially at every vertex. -/
theorem fittingKer_inf_fittingIm (f : RepHom V V) (i : Fin n) :
    (fittingKer f).sub i ⊓ (fittingIm f).sub i = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvker, u, rfl⟩
  rw [Submodule.mem_bot]
  have h2N : u ∈ (Subrep.ker (f.iter (V.totalDim + V.totalDim))).sub i := by
    change (f.iter (V.totalDim + V.totalDim)).apply i u = 0
    rw [RepHom.iter_add, RepHom.comp_apply]
    exact hvker
  rw [ker_iter_stabilizes_at_totalDim f V.totalDim] at h2N
  exact h2N

/-- The Fitting kernel and Fitting image span `V.space i` at every vertex. -/
theorem fittingKer_sup_fittingIm (f : RepHom V V) (i : Fin n) :
    (fittingKer f).sub i ⊔ (fittingIm f).sub i = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    ((fittingKer f).sub i) ((fittingIm f).sub i)
  rw [fittingKer_inf_fittingIm f i, finrank_bot, add_zero] at hsum
  have hrn : Module.finrank (VertexField d i) ↥((fittingIm f).sub i) +
      Module.finrank (VertexField d i) ↥((fittingKer f).sub i) =
      Module.finrank (VertexField d i) (V.space i) :=
    LinearMap.finrank_range_add_finrank_ker ((f.iter V.totalDim).apply i)
  change Module.finrank (VertexField d i) ↥((fittingKer f).sub i ⊔ (fittingIm f).sub i) = _
  omega

/-- **Fitting's Lemma**: $V \cong \ker(f^{\dim V}) \oplus \mathrm{im}(f^{\dim V})$. -/
def fittingIso (f : RepHom V V) :
    RepIso (prodRep (fittingKer f).toRep (fittingIm f).toRep) V := by
  refine RepIso.ofBijective (prodCoprod (fittingKer f).incl (fittingIm f).incl) ?_ ?_
  · intro i ⟨a, b⟩ ⟨a', b'⟩ h
    change a.1 + b.1 = a'.1 + b'.1 at h
    have hdiff : a.1 - a'.1 = b'.1 - b.1 := sub_eq_sub_iff_add_eq_add.mpr (by rw [h, add_comm])
    have hmem : a.1 - a'.1 ∈ (fittingKer f).sub i ⊓ (fittingIm f).sub i :=
      ⟨Submodule.sub_mem _ a.2 a'.2, hdiff ▸ Submodule.sub_mem _ b'.2 b.2⟩
    rw [fittingKer_inf_fittingIm f i, Submodule.mem_bot] at hmem
    have ha : a = a' := Subtype.ext (sub_eq_zero.mp hmem)
    have hb : b = b' := Subtype.ext (sub_eq_zero.mp (hdiff ▸ hmem)).symm
    exact Prod.ext ha hb
  · intro i v
    have hv : v ∈ (fittingKer f).sub i ⊔ (fittingIm f).sub i := by
      rw [fittingKer_sup_fittingIm f i]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- Restriction of `f` to `fittingIm f`. -/
def fittingRestrIm (f : RepHom V V) :
    RepHom (fittingIm f).toRep (fittingIm f).toRep :=
  RepHom.mk' (fun i ↦
    { toFun := fun v ↦ ⟨f.apply i v.1, by
        rcases v.2 with ⟨u, hu⟩
        refine ⟨f.apply i u, ?_⟩
        rw [← RepHom.comp_apply, RepHom.iter_comm, RepHom.comp_apply, hu]⟩
      map_add' := fun v w ↦ Subtype.ext (map_add (f.apply i) v.1 w.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (f.apply i) c v.1) })
    fun i j r x v ↦ Subtype.ext (f.comm i j r x v.1)

/-- The inclusion of `fittingIm f` intertwines `fittingRestrIm f` with `f`. -/
theorem fittingIm_incl_comp_restrIm (f : RepHom V V) :
    (fittingIm f).incl.comp (fittingRestrIm f) = f.comp (fittingIm f).incl := by
  ext i v; rfl

/-- The restriction of `f` to its Fitting image `fittingIm f` is an isomorphism. -/
theorem fittingRestrIm_isIso (f : RepHom V V) : (fittingRestrIm f).IsIso := by
  refine RepHom.isIso_of_end_isMono (fun i v w h ↦ ?_)
  have hsub : f.apply i (v.1 - w.1) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congr_arg Subtype.val h)
  have hmem : v.1 - w.1 ∈ (fittingKer f).sub i ⊓ (fittingIm f).sub i := by
    refine ⟨?_, Submodule.sub_mem _ v.2 w.2⟩
    change (f.iter V.totalDim).apply i (v.1 - w.1) = 0
    cases hN : V.totalDim with
    | zero =>
      have hVs := (totalDim_eq_zero_iff V).mp hN i
      exact hVs.elim _ _
    | succ N' =>
      rw [RepHom.iter_succ, ← RepHom.iter_comm, RepHom.comp_apply, hsub, map_zero]
  rw [fittingKer_inf_fittingIm f i, Submodule.mem_bot] at hmem
  exact Subtype.ext (sub_eq_zero.mp hmem)

end Fitting

/-! ### Indecomposability and Local Endomorphism Ring -/

section Indecomposable

/-- A species representation is indecomposable if it is nonzero and admits no nontrivial binary
direct-sum decomposition. -/
def IsIndec (V : SpeciesRep hB₀) : Prop :=
  V.totalDim ≠ 0 ∧
    ∀ A B : SpeciesRep hB₀, Nonempty (RepIso V (prodRep A B)) → A.totalDim = 0 ∨ B.totalDim = 0

/-- Indecomposability transfers along species representation isomorphisms. -/
theorem IsIndec.of_iso {V W : SpeciesRep hB₀} (hV : IsIndec V) (e : RepIso V W) :
    IsIndec W := by
  refine ⟨by rw [← e.totalDim_eq]; exact hV.1, fun A B ⟨e'⟩ ↦ hV.2 A B ⟨e.trans e'⟩⟩

/-- Every endomorphism of an indecomposable representation is an isomorphism or nilpotent. -/
theorem IsIndec.end_isIso_or_nilpotent {V : SpeciesRep hB₀} (hV : IsIndec V) (f : RepHom V V) :
    f.IsIso ∨ f.iter V.totalDim = 0 := by
  rcases hV.2 (fittingKer f).toRep (fittingIm f).toRep ⟨(fittingIso f).symm⟩ with hK | hI
  · left
    have hKs := (totalDim_eq_zero_iff (fittingKer f).toRep).mp hK
    have hiterMono : (f.iter V.totalDim).IsMono := fun i v w h ↦ by
      have hmem : v - w ∈ (fittingKer f).sub i := by
        change (f.iter V.totalDim).apply i (v - w) = 0
        rw [map_sub, h, sub_self]
      have h0 : (⟨v - w, hmem⟩ : (fittingKer f).toRep.space i) = 0 := (hKs i).elim _ _
      exact sub_eq_zero.mp (congr_arg Subtype.val h0)
    have hN : 1 ≤ V.totalDim := Nat.pos_of_ne_zero hV.1
    exact RepHom.isIso_of_end_isMono (RepHom.isMono_of_iter_isMono hN hiterMono)
  · right
    have hIs := (totalDim_eq_zero_iff (fittingIm f).toRep).mp hI
    ext i v
    have h0 : (⟨(f.iter V.totalDim).apply i v, ⟨v, rfl⟩⟩ : (fittingIm f).toRep.space i) = 0 :=
      (hIs i).elim _ _
    exact congr_arg Subtype.val h0

/-- Locality: the sum of two non-isomorphism endomorphisms of an indecomposable is non-iso. -/
theorem IsIndec.end_not_isIso_add {V : SpeciesRep hB₀} (hV : IsIndec V)
    {f g : RepHom V V} (hf : ¬ f.IsIso) (hg : ¬ g.IsIso) : ¬ (f + g).IsIso := by
  intro hfg
  let u : RepHom V V := hfg.toRepIso.invHom
  have hfg_u : (f + g).comp u = RepHom.id V := hfg.toRepIso.comp_inv
  have huf_not : ¬ (u.comp f).IsIso := by
    intro huf
    have hf_eq : f = (f + g).comp (u.comp f) := by
      rw [← RepHom.comp_assoc, hfg_u, RepHom.id_comp]
    exact hf (hf_eq ▸ hfg.comp huf)
  have hnil : (u.comp f).iter V.totalDim = 0 :=
    (hV.end_isIso_or_nilpotent (u.comp f)).resolve_left huf_not
  have hug_eq : u.comp g = RepHom.id V - u.comp f := by
    have hsum : u.comp f + u.comp g = RepHom.id V := by
      rw [← RepHom.comp_add]
      exact hfg.toRepIso.inv_comp
    exact eq_sub_of_add_eq' hsum
  let h := u.comp f
  let s : RepHom V V := ∑ k ∈ Finset.range V.totalDim, h.iter k
  have htele : (RepHom.id V - h).comp s = RepHom.id V := by
    rw [RepHom.sub_comp, RepHom.id_comp, RepHom.comp_sum, ← Finset.sum_sub_distrib]
    have hstep : ∀ k, h.iter k - h.comp (h.iter k) = h.iter k - h.iter (k + 1) := fun _ ↦ rfl
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun k ↦ h.iter k) V.totalDim, RepHom.iter_zero, hnil, sub_zero]
  have hug_iso : (u.comp g).IsIso := RepHom.isIso_of_end_rightInv (hug_eq ▸ htele)
  have hg_eq : g = (f + g).comp (u.comp g) := by
    rw [← RepHom.comp_assoc, hfg_u, RepHom.id_comp]
  exact hg (hg_eq ▸ hfg.comp hug_iso)

/-- If a finite sum of endomorphisms of an indecomposable is an isomorphism, some summand is. -/
theorem IsIndec.end_sum_isIso_exists {V : SpeciesRep hB₀} (hV : IsIndec V)
    {ι : Type*} (s : Finset ι) (f : ι → RepHom V V) (h : (∑ t ∈ s, f t).IsIso) :
    ∃ t ∈ s, (f t).IsIso := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty] at h
    exfalso
    have hid : RepHom.id V ≠ 0 := RepHom.id_ne_zero_of_totalDim_ne_zero hV.1
    have h0 : (0 : RepHom V V).comp (h.toRepIso.invHom) = RepHom.id V := h.toRepIso.comp_inv
    rw [RepHom.zero_comp] at h0
    exact hid h0.symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    by_cases hfa : (f a).IsIso
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · have hfs : (∑ t ∈ s, f t).IsIso := by
        by_contra hns
        exact hV.end_not_isIso_add hfa hns h
      rcases ih hfs with ⟨t, ht, hft⟩
      exact ⟨t, Finset.mem_insert_of_mem ht, hft⟩

end Indecomposable

/-! ### Krull–Schmidt Existence, Exchange, and Uniqueness -/

section KrullSchmidt

/-- Every finite-dimensional species representation decomposes as a finite direct sum of
indecomposable representations. -/
theorem exists_indec_decomp (V : SpeciesRep hB₀) :
    ∃ (m : ℕ) (F : Fin m → SpeciesRep hB₀),
      (∀ t, IsIndec (F t)) ∧ Nonempty (RepIso V (piRep F)) := by
  suffices h : ∀ N : ℕ, ∀ W : SpeciesRep hB₀, W.totalDim = N →
      ∃ (m : ℕ) (F : Fin m → SpeciesRep hB₀),
        (∀ t, IsIndec (F t)) ∧ Nonempty (RepIso W (piRep F)) from h V.totalDim V rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W hW
    by_cases h0 : W.totalDim = 0
    · refine ⟨0, Fin.elim0, fun t ↦ Fin.elim0 t, ⟨RepIso.ofTotalDimZero h0 ?_⟩⟩
      rw [totalDim_piRep]; simp
    · by_cases hind : IsIndec W
      · exact ⟨1, fun _ ↦ W, fun _ ↦ hind, ⟨(RepIso.piFinOne W).symm⟩⟩
      · have hsplit : ∃ A B : SpeciesRep hB₀,
            Nonempty (RepIso W (prodRep A B)) ∧ A.totalDim ≠ 0 ∧ B.totalDim ≠ 0 := by
          unfold IsIndec at hind
          push Not at hind
          rcases hind h0 with ⟨A, B, e, hA, hB⟩
          exact ⟨A, B, e, hA, hB⟩
        rcases hsplit with ⟨A, B, ⟨e⟩, hA0, hB0⟩
        have hdim : W.totalDim = A.totalDim + B.totalDim := by
          rw [e.totalDim_eq, totalDim_prodRep]
        have hAlt : A.totalDim < N := by omega
        have hBlt : B.totalDim < N := by omega
        rcases ih A.totalDim hAlt A rfl with ⟨m₁, F₁, hF₁, ⟨e₁⟩⟩
        rcases ih B.totalDim hBlt B rfl with ⟨m₂, F₂, hF₂, ⟨e₂⟩⟩
        let eqv : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
        let F : Fin (m₁ + m₂) → SpeciesRep hB₀ := fun t ↦ Sum.elim F₁ F₂ (eqv.symm t)
        refine ⟨m₁ + m₂, F, fun t ↦ ?_, ⟨?_⟩⟩
        · cases h : eqv.symm t with
          | inl s => simp [F, h, hF₁ s]
          | inr s => simp [F, h, hF₂ s]
        · have eSum : RepIso (piRep (Sum.elim F₁ F₂)) (piRep F) :=
            (RepIso.piEquiv (Sum.elim F₁ F₂) eqv.symm).symm
          exact (e.trans (RepIso.prodCongr e₁ e₂)).trans ((RepIso.prodPi F₁ F₂).trans eSum)

/-- **Krull–Schmidt Exchange Lemma**: if $V$ is indecomposable and $V \oplus W \cong \bigoplus F_t$
with all $F_t$ indecomposable, then $V \cong F_{t_0}$ and $W \cong \bigoplus_{t \neq t_0} F_t$
for some index $t_0$. -/
theorem krullSchmidt_exchange {m : ℕ} {V W : SpeciesRep hB₀}
    {F : Fin (m + 1) → SpeciesRep hB₀}
    (hV : IsIndec V) (hF : ∀ t, IsIndec (F t))
    (e : RepIso (prodRep V W) (piRep F)) :
    ∃ t₀ : Fin (m + 1), Nonempty (RepIso V (F t₀)) ∧
      Nonempty (RepIso W (piRep (fun u : Fin m ↦ F (t₀.succAbove u)))) := by
  let ιV : RepHom V (piRep F) := e.toHom.comp (prodInl V W)
  let πV : RepHom (piRep F) V := (prodFst V W).comp e.invHom
  have hsum : ∑ t : Fin (m + 1),
      (πV.comp (piIncl F t)).comp ((piProj F t).comp ιV) = RepHom.id V := by
    calc
      ∑ t : Fin (m + 1), (πV.comp (piIncl F t)).comp ((piProj F t).comp ιV)
        = ∑ t : Fin (m + 1), πV.comp (((piIncl F t).comp (piProj F t)).comp ιV) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [RepHom.comp_assoc]
      _ = πV.comp (∑ t : Fin (m + 1), ((piIncl F t).comp (piProj F t)).comp ιV) :=
          (RepHom.comp_sum _ _ _).symm
      _ = πV.comp ((∑ t : Fin (m + 1), (piIncl F t).comp (piProj F t)).comp ιV) := by
          rw [RepHom.sum_comp]
      _ = πV.comp ιV := by rw [sum_piIncl_comp_piProj, RepHom.id_comp]
      _ = RepHom.id V := by
          change ((prodFst V W).comp e.invHom).comp (e.toHom.comp (prodInl V W)) = _
          rw [RepHom.comp_assoc, ← RepHom.comp_assoc e.invHom, e.inv_comp, RepHom.id_comp]
          ext i v; rfl
  rcases hV.end_sum_isIso_exists Finset.univ
      (fun t ↦ (πV.comp (piIncl F t)).comp ((piProj F t).comp ιV))
      (hsum ▸ RepHom.isIso_id V) with ⟨t₀, _, ht₀⟩
  let α : RepHom V (F t₀) := (piProj F t₀).comp ιV
  let β : RepHom (F t₀) V := ht₀.toRepIso.invHom.comp (πV.comp (piIncl F t₀))
  have hβα : β.comp α = RepHom.id V := by
    rw [RepHom.comp_assoc]
    exact ht₀.toRepIso.inv_comp
  have hβ_epi : β.IsEpi := RepHom.isEpi_of_comp (hβα ▸ (RepHom.isIso_id V).2)
  have hseβ : ShortExact (Subrep.ker β).incl β := ShortExact.ofKer β hβ_epi
  have eSplit : RepIso (prodRep (Subrep.ker β).toRep V) (F t₀) :=
    hseβ.isoProdOfSplitsRight α hβα
  have hKer0 : (Subrep.ker β).toRep.totalDim = 0 :=
    ((hF t₀).2 _ _ ⟨eSplit.symm⟩).resolve_right hV.1
  have hα_iso : α.IsIso := by
    have hKerSub := (totalDim_eq_zero_iff (Subrep.ker β).toRep).mp hKer0
    have hβ_mono : β.IsMono := fun i x y h ↦ by
      have hmem : x - y ∈ (Subrep.ker β).sub i := by
        change β.apply i (x - y) = 0; rw [map_sub, h, sub_self]
      have h0 : (⟨x - y, hmem⟩ : (Subrep.ker β).toRep.space i) = 0 := (hKerSub i).elim _ _
      exact sub_eq_zero.mp (congr_arg Subtype.val h0)
    have hβ_iso : β.IsIso := ⟨hβ_mono, hβ_epi⟩
    have hβinv : hβ_iso.toRepIso.invHom.comp β = RepHom.id (F t₀) := hβ_iso.toRepIso.inv_comp
    have hα_eq : α = hβ_iso.toRepIso.invHom := by
      calc
        α = (RepHom.id (F t₀)).comp α := (RepHom.id_comp _).symm
        _ = (hβ_iso.toRepIso.invHom.comp β).comp α := by rw [hβinv]
        _ = hβ_iso.toRepIso.invHom.comp (β.comp α) := RepHom.comp_assoc _ _ _
        _ = hβ_iso.toRepIso.invHom := by rw [hβα, RepHom.comp_id]
    rw [hα_eq]
    exact RepHom.isIso_of_inv hβ_iso.toRepIso.comp_inv hβ_iso.toRepIso.inv_comp
  refine ⟨t₀, ⟨hα_iso.toRepIso⟩, ?_⟩
  let e' : RepIso (prodRep V W)
      (prodRep (F t₀) (piRep (fun u : Fin m ↦ F (t₀.succAbove u)))) :=
    e.trans (RepIso.piSplitAt F t₀)
  have htop : (prodFst _ _).comp (e'.toHom.comp (prodInl V W)) = α := by
    ext i v
    rfl
  exact exists_iso_of_block_topLeft_isIso e' (htop ▸ hα_iso)

/-- Direct-summand membership: an indecomposable direct summand of `⨁ F_t` (with all `F_t`
indecomposable) is isomorphic to some `F_t`. -/
theorem exists_iso_of_indec_directSummand {ι : Type} [Fintype ι]
    {V W : SpeciesRep hB₀} {F : ι → SpeciesRep hB₀}
    (hV : IsIndec V) (hF : ∀ t, IsIndec (F t))
    (e : RepIso (prodRep V W) (piRep F)) :
    ∃ t : ι, Nonempty (RepIso V (F t)) := by
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  cases hcard : Fintype.card ι with
  | zero =>
    exfalso
    have h0 : (piRep F).totalDim = 0 := by
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      rw [totalDim_piRep]; simp
    have hdim := e.totalDim_eq
    rw [totalDim_prodRep, h0] at hdim
    exact hV.1 (by omega)
  | succ m =>
    let eqv' : Fin (m + 1) ≃ ι := (finCongr hcard.symm).trans eqv
    let e' : RepIso (prodRep V W) (piRep (fun s : Fin (m + 1) ↦ F (eqv' s))) :=
      e.trans (RepIso.piEquiv F eqv').symm
    rcases krullSchmidt_exchange hV (fun s ↦ hF (eqv' s)) e' with ⟨s₀, hIso, _⟩
    exact ⟨eqv' s₀, hIso⟩

/-- **Krull–Schmidt Uniqueness**: any two indecomposable decompositions of isomorphic
representations agree up to permutation and componentwise isomorphism. -/
theorem krullSchmidt_unique :
    ∀ {m k : ℕ} {F : Fin m → SpeciesRep hB₀} {G : Fin k → SpeciesRep hB₀},
      (∀ s, IsIndec (F s)) → (∀ t, IsIndec (G t)) →
      Nonempty (RepIso (piRep F) (piRep G)) →
      ∃ σ : Fin m ≃ Fin k, ∀ s, Nonempty (RepIso (F s) (G (σ s)))
  | 0, 0, _, _, _, _, _ => ⟨Equiv.refl _, fun s ↦ Fin.elim0 s⟩
  | 0, k + 1, F, G, _, hG, ⟨e⟩ => by
    exfalso
    have h0 : (piRep F).totalDim = 0 := by rw [totalDim_piRep]; simp
    have hpos : 0 < (piRep G).totalDim := by
      rw [totalDim_piRep]
      exact Finset.sum_pos (fun t _ ↦ Nat.pos_of_ne_zero (hG t).1) Finset.univ_nonempty
    rw [← e.totalDim_eq, h0] at hpos
    exact Nat.lt_irrefl 0 hpos
  | m + 1, 0, F, G, hF, _, ⟨e⟩ => by
    exfalso
    have h0 : (piRep G).totalDim = 0 := by rw [totalDim_piRep]; simp
    have hpos : 0 < (piRep F).totalDim := by
      rw [totalDim_piRep]
      exact Finset.sum_pos (fun s _ ↦ Nat.pos_of_ne_zero (hF s).1) Finset.univ_nonempty
    rw [e.totalDim_eq, h0] at hpos
    exact Nat.lt_irrefl 0 hpos
  | m + 1, k + 1, F, G, hF, hG, ⟨e⟩ => by
    let eSplit : RepIso (prodRep (F 0) (piRep (fun u : Fin m ↦ F u.succ))) (piRep G) :=
      (RepIso.piSplitAt F 0).symm.trans e
    rcases krullSchmidt_exchange (hF 0) hG eSplit with ⟨t₀, hIso0, hRest⟩
    rcases krullSchmidt_unique (fun u ↦ hF u.succ) (fun u ↦ hG (t₀.succAbove u)) hRest with
      ⟨σ', hσ'⟩
    let σFun : Fin (m + 1) → Fin (k + 1) := Fin.cases t₀ (fun u ↦ t₀.succAbove (σ' u))
    have hσ_bij : Function.Bijective σFun := by
      refine ⟨?_, ?_⟩
      · intro s₁ s₂ h
        refine Fin.cases (fun h ↦ ?_) (fun u₁ h ↦ ?_) s₁ h
        · refine Fin.cases (fun _ ↦ rfl) (fun u₂ h ↦ ?_) s₂ h
          exact absurd h.symm (Fin.succAbove_ne t₀ (σ' u₂))
        · refine Fin.cases (fun h ↦ ?_) (fun u₂ h ↦ ?_) s₂ h
          · exact absurd h (Fin.succAbove_ne t₀ (σ' u₁))
          · congr 1
            exact σ'.injective (Fin.succAbove_right_injective h)
      · intro t
        by_cases ht : t = t₀
        · exact ⟨0, by simp [σFun, ht]⟩
        · rcases Fin.exists_succAbove_eq ht with ⟨v, rfl⟩
          exact ⟨(σ'.symm v).succ, by simp [σFun]⟩
    refine ⟨Equiv.ofBijective σFun hσ_bij, fun s ↦ ?_⟩
    refine Fin.cases ?_ ?_ s
    · simpa [σFun] using hIso0
    · intro u
      simpa [σFun] using hσ' u

end KrullSchmidt

/-! ### Happel–Ringel Mono/Epi Lemma -/

section HappelRingel

/-- An extension class fixed by `RepExt1.postComp h` is fixed by every iterate `h.iter k`. -/
theorem RepExt1.postComp_iter_eq {U V : SpeciesRep hB₀} (h : RepHom V V) (η : RepExt1 U V)
    (hfix : RepExt1.postComp h η = η) : ∀ k : ℕ, RepExt1.postComp (h.iter k) η = η
  | 0 => RepExt1.postComp_id η
  | k + 1 => by
    rw [RepHom.iter_succ, RepExt1.postComp_comp, postComp_iter_eq h η hfix k, hfix]

/-- **Happel–Ringel Lemma**: if $X$ and $Y$ are indecomposable with
$\mathrm{Ext}^1(Y, X) = 0$, then every nonzero morphism $f : X \to Y$ is either
a monomorphism or an epimorphism. -/
theorem happelRingel_mono_or_epi {X Y : SpeciesRep hB₀}
    (hX : IsIndec X) (hY : IsIndec Y) (hext : Subsingleton (RepExt1 Y X))
    (f : RepHom X Y) (hf : f ≠ 0) :
    f.IsMono ∨ f.IsEpi := by
  let I : SpeciesRep hB₀ := (Subrep.im f).toRep
  let p : RepHom X I := Subrep.toIm f
  let j : RepHom I Y := (Subrep.im f).incl
  let C : SpeciesRep hB₀ := (Subrep.im f).quotRep
  let q : RepHom Y C := (Subrep.im f).quotMk
  have hjp : j.comp p = f := Subrep.incl_comp_toIm f
  have hp_epi : p.IsEpi := Subrep.toIm_isEpi f
  have hI_ne : I.totalDim ≠ 0 := by
    intro h0
    apply hf
    have hIs := (totalDim_eq_zero_iff I).mp h0
    rw [← hjp]
    ext i x
    have hp0 : p.apply i x = 0 := (hIs i).elim _ _
    simp [RepHom.comp_apply, hp0]
  have hseY : ShortExact j q := ShortExact.ofSubrep (Subrep.im f)
  have hseX : ShortExact (Subrep.ker p).incl p :=
    { mono := (Subrep.ker p).incl_isMono
      epi := hp_epi
      exact := fun i ↦ by
        change LinearMap.range (LinearMap.ker (p.apply i)).subtype = LinearMap.ker (p.apply i)
        exact Submodule.range_subtype _ }
  let η : RepExt1 C I := hseY.extClass
  rcases hseX.postComp_ext1_surjective C η with ⟨η', hη'⟩
  have hpre0 : RepExt1.preComp q η' = 0 := Subsingleton.elim _ _
  have hmem : η' ∈ LinearMap.range (hseY.connContra X) := by
    rw [hseY.range_connContra_eq_ker_preComp X]
    exact hpre0
  rcases hmem with ⟨g, hg⟩
  let h : RepHom I I := p.comp g
  have hfix : RepExt1.postComp h η = η := by
    rw [RepExt1.postComp_comp]
    exact (congr_arg (RepExt1.postComp p) hg).trans hη'
  let K' : SpeciesRep hB₀ := (fittingKer h).toRep
  let J' : SpeciesRep hB₀ := (fittingIm h).toRep
  by_cases hJ : J'.totalDim = 0
  · right
    have hJs := (totalDim_eq_zero_iff J').mp hJ
    have hN0 : h.iter I.totalDim = 0 := by
      ext i v
      have h0 : (⟨(h.iter I.totalDim).apply i v, ⟨v, rfl⟩⟩ : J'.space i) = 0 :=
        (hJs i).elim _ _
      exact congr_arg Subtype.val h0
    have hη0 : hseY.extClass = 0 := by
      calc
        hseY.extClass = RepExt1.postComp (h.iter I.totalDim) η :=
          (RepExt1.postComp_iter_eq h η hfix I.totalDim).symm
        _ = RepExt1.postComp (0 : RepHom I I) η := by rw [hN0]
        _ = 0 := RepExt1.postComp_zero η
    rcases (hseY.splits_right_iff_extClass_eq_zero).mpr hη0 with ⟨s, hs⟩
    have eY : RepIso (prodRep I C) Y := hseY.isoProdOfSplitsRight s hs
    have hC0 : C.totalDim = 0 := (hY.2 I C ⟨eY.symm⟩).resolve_left hI_ne
    have hCs := (totalDim_eq_zero_iff C).mp hC0
    intro i y
    have hq0 : q.apply i y = 0 := (hCs i).elim _ _
    have hy_im : y ∈ LinearMap.range (j.apply i) := by
      rw [hseY.exact i]; exact hq0
    rcases hy_im with ⟨v, hv⟩
    rcases hp_epi i v with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← hjp, RepHom.comp_apply, hx, hv]
  · left
    let eFit : RepIso (prodRep K' J') I := fittingIso h
    let ιJ : RepHom J' I := (fittingIm h).incl
    let πJ : RepHom I J' := (prodSnd K' J').comp eFit.invHom
    let rJ : RepHom J' J' := fittingRestrIm h
    let u : RepHom J' J' := (fittingRestrIm_isIso h).toRepIso.invHom
    have hπι : πJ.comp ιJ = RepHom.id J' := by
      have hιeq : ιJ = eFit.toHom.comp (prodInr K' J') := by
        ext i v
        change v.1 = (0 : I.space i) + v.1
        rw [zero_add]
      rw [hιeq]
      change ((prodSnd K' J').comp eFit.invHom).comp (eFit.toHom.comp (prodInr K' J')) = _
      rw [RepHom.comp_assoc, ← RepHom.comp_assoc eFit.invHom, eFit.inv_comp, RepHom.id_comp]
      ext i v; rfl
    let α : RepHom J' X := g.comp ιJ
    let β : RepHom X J' := (u.comp πJ).comp p
    have hβα : β.comp α = RepHom.id J' := by
      calc
        β.comp α = u.comp (πJ.comp ((p.comp g).comp ιJ)) := by
          simp only [β, α, RepHom.comp_assoc]
        _ = u.comp (πJ.comp (ιJ.comp rJ)) := by
          rw [fittingIm_incl_comp_restrIm h]
        _ = u.comp ((πJ.comp ιJ).comp rJ) := by rw [← RepHom.comp_assoc πJ]
        _ = u.comp rJ := by rw [hπι, RepHom.id_comp]
        _ = RepHom.id J' := (fittingRestrIm_isIso h).toRepIso.inv_comp
    have hβ_epi : β.IsEpi := RepHom.isEpi_of_comp (hβα ▸ (RepHom.isIso_id J').2)
    have hseβ : ShortExact (Subrep.ker β).incl β := ShortExact.ofKer β hβ_epi
    have eX : RepIso (prodRep (Subrep.ker β).toRep J') X := hseβ.isoProdOfSplitsRight α hβα
    have hKerβ0 : (Subrep.ker β).toRep.totalDim = 0 :=
      (hX.2 _ _ ⟨eX.symm⟩).resolve_right hJ
    have hXJ : X.totalDim = J'.totalDim := by
      rw [← eX.totalDim_eq, totalDim_prodRep, hKerβ0, zero_add]
    have hJI : J'.totalDim ≤ I.totalDim := (fittingIm h).totalDim_le
    have hXI : X.totalDim = (Subrep.ker p).toRep.totalDim + I.totalDim := hseX.totalDim_eq
    have hKerp0 : (Subrep.ker p).toRep.totalDim = 0 := by omega
    have hKerps := (totalDim_eq_zero_iff (Subrep.ker p).toRep).mp hKerp0
    have hp_mono : p.IsMono := fun i x₁ x₂ hx ↦ by
      have hmem : x₁ - x₂ ∈ (Subrep.ker p).sub i := by
        change p.apply i (x₁ - x₂) = 0; rw [map_sub, hx, sub_self]
      have h0 : (⟨x₁ - x₂, hmem⟩ : (Subrep.ker p).toRep.space i) = 0 := (hKerps i).elim _ _
      exact sub_eq_zero.mp (congr_arg Subtype.val h0)
    rw [← hjp]
    exact RepHom.isMono_comp (Subrep.im f).incl_isMono hp_mono

/-- Every nonzero endomorphism of a rigid indecomposable representation is an isomorphism. -/
theorem IsIndec.end_isIso_of_ne_zero {X : SpeciesRep hB₀} (hX : IsIndec X)
    (hrigid : Subsingleton (RepExt1 X X)) {f : RepHom X X} (hf : f ≠ 0) :
    f.IsIso := by
  rcases happelRingel_mono_or_epi hX hX hrigid f hf with hm | he
  · exact RepHom.isIso_of_end_isMono hm
  · exact RepHom.isIso_of_end_isEpi he

/-- Every nonzero endomorphism of a rigid indecomposable representation has a left inverse. -/
theorem IsIndec.end_exists_leftInv {X : SpeciesRep hB₀} (hX : IsIndec X)
    (hrigid : Subsingleton (RepExt1 X X)) (f : RepHom X X) (hf : f ≠ 0) :
    ∃ g : RepHom X X, g.comp f = RepHom.id X :=
  ⟨(hX.end_isIso_of_ne_zero hrigid hf).toRepIso.invHom,
    (hX.end_isIso_of_ne_zero hrigid hf).toRepIso.inv_comp⟩

end HappelRingel

/-! ### Directedness, Linear Independence, and the `r + |Q| ≤ n` Bound for Rigid Families -/

section RigidBound

/-- Nonzero morphism relation between distinct members of a family `M`. -/
def HasNonzeroHom {r : ℕ} (M : Fin r → SpeciesRep hB₀) (a b : Fin r) : Prop :=
  a ≠ b ∧ ∃ f : RepHom (M a) (M b), f ≠ 0

/-- Any 2-cycle `X → Y → X` of non-isomorphic indecomposables with rigid `X` composes to `0`. -/
theorem rigid_comp_two_eq_zero {X Y : SpeciesRep hB₀}
    (hX : IsIndec X) (hY : IsIndec Y) (hne : IsEmpty (RepIso X Y))
    (hExtX : Subsingleton (RepExt1 X X))
    (f : RepHom X Y) (g : RepHom Y X) :
    g.comp f = 0 := by
  by_contra hgf
  have hiso : (g.comp f).IsIso := hX.end_isIso_of_ne_zero hExtX hgf
  let β : RepHom Y X := hiso.toRepIso.invHom.comp g
  have hβf : β.comp f = RepHom.id X := by
    rw [RepHom.comp_assoc]; exact hiso.toRepIso.inv_comp
  have hβ_epi : β.IsEpi := RepHom.isEpi_of_comp (hβf ▸ (RepHom.isIso_id X).2)
  have hseβ : ShortExact (Subrep.ker β).incl β := ShortExact.ofKer β hβ_epi
  have eY : RepIso (prodRep (Subrep.ker β).toRep X) Y := hseβ.isoProdOfSplitsRight f hβf
  have hKer0 : (Subrep.ker β).toRep.totalDim = 0 := (hY.2 _ _ ⟨eY.symm⟩).resolve_right hX.1
  exact hne.false ((RepIso.prodZeroLeft _ X hKer0).symm.trans eY)

/-- A family of pairwise non-isomorphic rigid indecomposable representations admits no directed
cycle of nonzero morphisms. -/
theorem rigid_no_cycle {r : ℕ} (M : Fin r → SpeciesRep hB₀)
    (hInd : ∀ a, IsIndec (M a))
    (hPair : ∀ a b, a ≠ b → IsEmpty (RepIso (M a) (M b)))
    (hExt : ∀ a b, Subsingleton (RepExt1 (M a) (M b))) :
    ∀ a : Fin r, ¬ Relation.TransGen (HasNonzeroHom M) a a := by
  classical
  let HasCycle : ℕ → Prop := fun m ↦
    ∃ hm : 2 ≤ m, ∃ c : Fin m → Fin r,
      ∀ t : Fin m, HasNonzeroHom M (c t) (c ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
  have hcomp_eq : ∀ {A B C : SpeciesRep hB₀}, A = C →
      IsIndec A → IsIndec B → IsEmpty (RepIso A B) → Subsingleton (RepExt1 A A) →
      ∀ (f₁ : RepHom A B) (f₂ : RepHom B C), f₂.comp f₁ = 0 := by
    rintro A B _ rfl hA hB hne hExtA f₁ f₂
    exact rigid_comp_two_eq_zero hA hB hne hExtA f₁ f₂
  have hNoCycle : ∀ m, ¬ HasCycle m := by
    intro m₀ hm₀
    have hex : ∃ m, HasCycle m := ⟨m₀, hm₀⟩
    let m := Nat.find hex
    have hm : HasCycle m := Nat.find_spec hex
    have hmin : ∀ k < m, ¬ HasCycle k := fun k hk ↦ Nat.find_min hex hk
    rcases hm with ⟨hm2, c, hc⟩
    let next : Fin m → Fin m := fun t ↦ ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    let f : ∀ t : Fin m, RepHom (M (c t)) (M (c (next t))) := fun t ↦ (hc t).2.choose
    have hf_ne : ∀ t : Fin m, f t ≠ 0 := fun t ↦ (hc t).2.choose_spec
    have hcomp0 : ∀ t : Fin m, (f (next t)).comp (f t) = 0 := by
      intro t
      by_cases hm_eq : m = 2
      · have hnn : next (next t) = t := by
          ext; change ((t.1 + 1) % m + 1) % m = t.1
          have ht : t.1 < 2 := hm_eq ▸ t.2
          have h1 : ((t.1 + 1) % 2 + 1) % 2 = t.1 := by omega
          simpa only [hm_eq] using h1
        exact hcomp_eq (congr_arg (fun s ↦ M (c s)) hnn.symm)
          (hInd (c t)) (hInd (c (next t))) (hPair _ _ (hc t).1) (hExt _ _) (f t) (f (next t))
      · by_contra hne0
        have hm3 : 3 ≤ m := by omega
        have hc_ne : c t ≠ c (next (next t)) := by
          intro heq
          apply hmin 2 (by omega)
          refine ⟨le_rfl, fun s ↦ if s.1 = 0 then c t else c (next t), fun s ↦ ?_⟩
          fin_cases s
          · simpa using hc t
          · change HasNonzeroHom M (c (next t)) (c t)
            have h2 : HasNonzeroHom M (c (next t)) (c (next (next t))) := hc (next t)
            rwa [← heq] at h2
        apply hmin (m - 1) (by omega)
        refine ⟨by omega, fun u : Fin (m - 1) ↦
            c ⟨(t.1 + (if u.1 = 0 then 0 else u.1 + 1)) % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
        intro u
        dsimp only
        by_cases hu0 : u.1 = 0
        · have hidx1 : (⟨(t.1 + (if u.1 = 0 then 0 else u.1 + 1)) % m,
              Nat.mod_lt _ (by omega)⟩ : Fin m) = t := by
            ext; simp [hu0, Nat.mod_eq_of_lt t.2]
          have hidx2 : (⟨(t.1 + (if (u.1 + 1) % (m - 1) = 0 then 0 else
              (u.1 + 1) % (m - 1) + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              next (next t) := by
            ext
            have h1 : (u.1 + 1) % (m - 1) = 1 := by
              rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega)]
            simp only [h1, one_ne_zero, ↓reduceIte, next]
            rw [Nat.mod_add_mod, add_assoc]
          rw [hidx1, hidx2]
          exact ⟨hc_ne, (f (next t)).comp (f t), hne0⟩
        · have hlt : u.1 < m - 1 := u.2
          let s : Fin m := ⟨(t.1 + (u.1 + 1)) % m, Nat.mod_lt _ (by omega)⟩
          have hidx1 : (⟨(t.1 + (if u.1 = 0 then 0 else u.1 + 1)) % m,
              Nat.mod_lt _ (by omega)⟩ : Fin m) = s := by
            ext; simp [hu0, s]
          have hidx2 : (⟨(t.1 + (if (u.1 + 1) % (m - 1) = 0 then 0 else
              (u.1 + 1) % (m - 1) + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
              next s := by
            ext
            by_cases hlast : u.1 + 1 = m - 1
            · have hmod0 : (u.1 + 1) % (m - 1) = 0 := by rw [hlast, Nat.mod_self]
              simp only [hmod0, ↓reduceIte, add_zero, next, s]
              have heq : t.1 + (u.1 + 1) + 1 = t.1 + m := by omega
              rw [Nat.mod_add_mod, heq, Nat.add_mod_right]
            · have hlt' : u.1 + 1 < m - 1 := by omega
              have hmod : (u.1 + 1) % (m - 1) = u.1 + 1 := Nat.mod_eq_of_lt hlt'
              have hne0' : u.1 + 1 ≠ 0 := by omega
              simp only [hmod, hne0', ↓reduceIte, next, s]
              rw [Nat.mod_add_mod]
              congr 1
          rw [hidx1, hidx2]
          exact hc s
    have hall_mono : ∀ t : Fin m, (f t).IsMono := by
      intro t
      have hnot_epi : ¬ (f t).IsEpi := by
        intro hepi
        apply hf_ne (next t)
        ext i y
        rcases hepi i y with ⟨x, rfl⟩
        exact congr_arg (fun φ : RepHom (M (c t)) (M (c (next (next t)))) ↦ φ.apply i x) (hcomp0 t)
      exact (happelRingel_mono_or_epi (hInd _) (hInd _) (hExt _ _) (f t) (hf_ne t)).resolve_right
        hnot_epi
    let t₀ : Fin m := ⟨0, by omega⟩
    have hm1 := hall_mono (next t₀)
    apply hf_ne t₀
    ext i x
    apply hm1 i
    have h0 := congr_arg
      (fun φ : RepHom (M (c t₀)) (M (c (next (next t₀)))) ↦ φ.apply i x) (hcomp0 t₀)
    simpa [RepHom.comp_apply] using h0
  intro a hcyc
  have hpath : ∀ {x y : Fin r}, Relation.TransGen (HasNonzeroHom M) x y →
      ∃ (L : List (Fin r)) (hne : L ≠ []), L.head? = some x ∧
        (∀ k (hk : k + 1 < L.length), HasNonzeroHom M L[k] L[k + 1]) ∧
        HasNonzeroHom M (L.getLast hne) y := by
    intro x y h
    induction h with
    | single hxy =>
      refine ⟨[x], List.cons_ne_nil _ _, rfl, fun k hk ↦ by simp at hk, hxy⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨L, hne, hhead, hchain, hlast⟩
      refine ⟨L ++ [b], List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
      · cases L with
        | nil => exact absurd rfl hne
        | cons h t => simpa using hhead
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hk1 : k + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
          exact hchain k hk1
        · have hkeq : k = L.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have hlast_eq : L[k] = L.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1
          rw [hlast_eq]
          have hidx0 : k + 1 - L.length = 0 := by omega
          simpa [hidx0] using hlast
      · simpa [List.getLast_append_singleton] using hbc
  rcases hpath hcyc with ⟨L, hne, hhead, hchain, hlast⟩
  have hlen : 1 ≤ L.length := Nat.pos_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt
    have h1 : L.length = 1 := by omega
    cases L with
    | nil => simp at h1
    | cons x t =>
      cases t with
      | nil =>
        have hx : x = a := Option.some.inj hhead
        subst hx
        exact hlast.1 rfl
      | cons _ _ => simp at h1
  apply hNoCycle L.length
  refine ⟨hlen2, fun t ↦ L[t.1], fun t ↦ ?_⟩
  by_cases hlast_t : t.1 + 1 < L.length
  · have hmod : (t.1 + 1) % L.length = t.1 + 1 := Nat.mod_eq_of_lt hlast_t
    simpa [hmod] using hchain t.1 hlast_t
  · have hteq : t.1 + 1 = L.length := by omega
    have hmod : (t.1 + 1) % L.length = 0 := by rw [hteq, Nat.mod_self]
    have h0 : L[0]'(by omega) = a := by
      cases L with
      | nil => exact absurd rfl hne
      | cons x _ => exact Option.some.inj hhead
    have hlast_eq : L[t.1] = L.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    simpa [hmod, h0, hlast_eq] using hlast

/-- Every nonempty subset of a rigid pairwise non-isomorphic indecomposable family contains a
sink (an object having no nonzero morphisms to any other member of the subset). -/
theorem exists_sink_of_rigid {r : ℕ} (M : Fin r → SpeciesRep hB₀)
    (hInd : ∀ a, IsIndec (M a))
    (hPair : ∀ a b, a ≠ b → IsEmpty (RepIso (M a) (M b)))
    (hExt : ∀ a b, Subsingleton (RepExt1 (M a) (M b)))
    (S : Finset (Fin r)) (hS : S.Nonempty) :
    ∃ a₀ ∈ S, ∀ b ∈ S, b ≠ a₀ → Subsingleton (RepHom (M a₀) (M b)) := by
  let R : Fin r → Fin r → Prop := fun b a ↦ Relation.TransGen (HasNonzeroHom M) a b
  have htrans : IsTrans (Fin r) R := ⟨fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h2 h1⟩
  have hirrefl : Std.Irrefl R := ⟨fun a h ↦ rigid_no_cycle M hInd hPair hExt a h⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  let a₀ := hwf.min (S : Set (Fin r)) hS
  have ha₀_mem : a₀ ∈ S := hwf.min_mem (S : Set (Fin r)) hS
  refine ⟨a₀, ha₀_mem, fun b hb hne ↦ ?_⟩
  refine ⟨fun f g ↦ ?_⟩
  by_contra hfg
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hfg
  have hR : R b a₀ := Relation.TransGen.single ⟨hne.symm, f - g, hsub⟩
  exact hwf.not_lt_min (S : Set (Fin r)) hb hR

/-- Dimension vectors of a rigid pairwise non-isomorphic indecomposable family supported away from
`Q`, together with the standard basis vectors of `Q`, are `ℤ`-linearly independent. -/
theorem rigid_dimVec_linearIndep {r : ℕ} (M : Fin r → SpeciesRep hB₀)
    (hInd : ∀ a, IsIndec (M a))
    (hPair : ∀ a b, a ≠ b → IsEmpty (RepIso (M a) (M b)))
    (hExt : ∀ a b, Subsingleton (RepExt1 (M a) (M b)))
    (Q : Finset (Fin n)) (hQ : ∀ a, ∀ q ∈ Q, Subsingleton ((M a).space q))
    (c : Fin r → ℤ) (μ : Fin n → ℤ) (hμ : ∀ q ∉ Q, μ q = 0)
    (hsum : (∑ a : Fin r, c a • (M a).dimVec) + μ = 0) :
    c = 0 ∧ μ = 0 := by
  classical
  have hμ0 : μ = 0 := by
    funext q
    by_cases hq : q ∈ Q
    · have hq0 := congr_fun hsum q
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq0
      have hMq0 : ∀ a : Fin r, (M a).dimVec q = 0 := fun a ↦ by
        have := hQ a q hq
        simp [dimVec_apply, Module.finrank_zero_of_subsingleton]
      simp only [hMq0, mul_zero, Finset.sum_const_zero, zero_add] at hq0
      exact hq0
    · exact hμ q hq
  refine ⟨?_, hμ0⟩
  rw [hμ0, add_zero] at hsum
  by_contra hc_ne
  let S : Finset (Fin r) := Finset.univ.filter (fun a ↦ c a ≠ 0)
  have hS : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    apply hc_ne
    funext a
    by_contra ha
    have : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    rw [hEmp] at this
    exact Finset.notMem_empty a this
  rcases exists_sink_of_rigid M hInd hPair hExt S hS with ⟨a₀, ha₀S, hsink⟩
  have ha₀_ne : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀S).2
  suffices hmain : ∀ c' : Fin r → ℤ,
      (∑ a : Fin r, c' a • (M a).dimVec = 0) →
      (∀ b, c' b ≠ 0 → b ≠ a₀ → Subsingleton (RepHom (M a₀) (M b))) →
      0 < c' a₀ → False by
    by_cases hpos : 0 < c a₀
    · exact hmain c hsum
        (fun b hb hne ↦ hsink b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩) hne) hpos
    · refine hmain (-c) ?_ ?_ (by simp only [Pi.neg_apply]; omega)
      · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hsum, neg_zero]
      · intro b hb hne
        have hcb : c b ≠ 0 := fun h0 ↦ hb (by simp [h0])
        exact hsink b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩) hne
  intro c' hsum' hsink' hpos'
  let p : Fin r → ℕ := fun a ↦ (c' a).toNat
  let q : Fin r → ℕ := fun a ↦ (-c' a).toNat
  have hcpq : ∀ a, c' a = (p a : ℤ) - (q a : ℤ) := fun a ↦ by
    dsimp only [p, q]; omega
  let X : SpeciesRep hB₀ := piRep (fun a : Fin r ↦ powRep (M a) (p a))
  let Y : SpeciesRep hB₀ := piRep (fun a : Fin r ↦ powRep (M a) (q a))
  have hXdim : X.dimVec = ∑ a : Fin r, (p a : ℤ) • (M a).dimVec := by
    rw [dimVec_piRep]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dimVec_piRep, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    funext i; simp
  have hYdim : Y.dimVec = ∑ a : Fin r, (q a : ℤ) • (M a).dimVec := by
    rw [dimVec_piRep]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [dimVec_piRep, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    funext i; simp
  have hXYdim : X.dimVec = Y.dimVec := by
    rw [hXdim, hYdim, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have : ∀ a : Fin r, (p a : ℤ) • (M a).dimVec - (q a : ℤ) • (M a).dimVec =
        c' a • (M a).dimVec := fun a ↦ by
      rw [← sub_smul, hcpq a]
    simp_rw [this]
    exact hsum'
  have hHomY : Subsingleton (RepHom (M a₀) Y) := by
    refine (homPiRight (M a₀) (fun a ↦ powRep (M a) (q a))).toEquiv.subsingleton_congr.mpr ?_
    refine @Pi.instSubsingleton _ _ (fun b ↦ ?_)
    refine (homPiRight (M a₀) (fun _ : Fin (q b) ↦ M b)).toEquiv.subsingleton_congr.mpr ?_
    refine @Pi.instSubsingleton _ _ (fun t ↦ ?_)
    have hqb : 0 < q b := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ t))
    have hcb_neg : c' b < 0 := by dsimp only [q] at hqb; omega
    have hne : b ≠ a₀ := fun h ↦ by subst h; omega
    exact hsink' b (ne_of_lt hcb_neg) hne
  have hExtY : Subsingleton (RepExt1 (M a₀) Y) := by
    refine (ext1PiRight (M a₀) (fun a ↦ powRep (M a) (q a))).toEquiv.subsingleton_congr.mpr ?_
    refine @Pi.instSubsingleton _ _ (fun b ↦ ?_)
    refine (ext1PiRight (M a₀) (fun _ : Fin (q b) ↦ M b)).toEquiv.subsingleton_congr.mpr ?_
    exact @Pi.instSubsingleton _ _ (fun _ ↦ hExt a₀ b)
  have hExtX : Subsingleton (RepExt1 (M a₀) X) := by
    refine (ext1PiRight (M a₀) (fun a ↦ powRep (M a) (p a))).toEquiv.subsingleton_congr.mpr ?_
    refine @Pi.instSubsingleton _ _ (fun b ↦ ?_)
    refine (ext1PiRight (M a₀) (fun _ : Fin (p b) ↦ M b)).toEquiv.subsingleton_congr.mpr ?_
    exact @Pi.instSubsingleton _ _ (fun _ ↦ hExt a₀ b)
  have heulY : eulerOp B₀ d (M a₀).dimVec Y.dimVec = 0 := by
    rw [← finrank_hom_sub_finrank_ext1 (M a₀) Y,
      Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
    simp
  have heulX : eulerOp B₀ d (M a₀).dimVec X.dimVec = 0 := by
    rw [hXYdim]; exact heulY
  have hHomX0 : Module.finrank (ZMod 2) (RepHom (M a₀) X) = 0 := by
    have h := finrank_hom_sub_finrank_ext1 (M a₀) X
    have hE0 : Module.finrank (ZMod 2) (RepExt1 (M a₀) X) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [heulX, hE0] at h
    omega
  have hHomX_pos : 0 < Module.finrank (ZMod 2) (RepHom (M a₀) X) := by
    have hp0 : 0 < p a₀ := by dsimp only [p]; omega
    let ι : RepHom (M a₀) X :=
      (piIncl (fun a ↦ powRep (M a) (p a)) a₀).comp
        (piIncl (fun _ : Fin (p a₀) ↦ M a₀) ⟨0, hp0⟩)
    let π : RepHom X (M a₀) :=
      (piProj (fun _ : Fin (p a₀) ↦ M a₀) ⟨0, hp0⟩).comp
        (piProj (fun a ↦ powRep (M a) (p a)) a₀)
    have hπι : π.comp ι = RepHom.id (M a₀) := by
      rw [RepHom.comp_assoc, ← RepHom.comp_assoc (piProj _ a₀),
        piProj_comp_piIncl_self, RepHom.id_comp, piProj_comp_piIncl_self]
    have hne : ι ≠ 0 := by
      intro h0
      rw [h0, RepHom.comp_zero] at hπι
      exact RepHom.id_ne_zero_of_totalDim_ne_zero (hInd a₀).1 hπι.symm
    have : Nontrivial (RepHom (M a₀) X) := ⟨⟨ι, 0, hne⟩⟩
    exact Module.finrank_pos
  omega

/-- **Cardinality bound**: a rigid pairwise non-isomorphic indecomposable family supported away
from `Q` satisfies $r + |Q| \le n$. -/
theorem card_rigid_add_card_le {r : ℕ} (M : Fin r → SpeciesRep hB₀)
    (hInd : ∀ a, IsIndec (M a))
    (hPair : ∀ a b, a ≠ b → IsEmpty (RepIso (M a) (M b)))
    (hExt : ∀ a b, Subsingleton (RepExt1 (M a) (M b)))
    (Q : Finset (Fin n)) (hQ : ∀ a, ∀ q ∈ Q, Subsingleton ((M a).space q)) :
    r + Q.card ≤ n := by
  classical
  let v : Fin r ⊕ Q → (Fin n → ℚ) := fun x ↦ match x with
    | Sum.inl a => fun i ↦ ((M a).dimVec i : ℚ)
    | Sum.inr q => Pi.single q.1 (1 : ℚ)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ x : Fin r ⊕ Q, (g x).den
    have hDpos : (0 : ℚ) < (D : ℚ) := by
      have : 0 < D := Finset.prod_pos fun x _ ↦ (g x).pos
      exact_mod_cast this
    let gZ : Fin r ⊕ Q → ℤ := fun x ↦
      (g x).num * ↑(∏ y ∈ Finset.univ.erase x, (g y).den)
    have hgZ : ∀ x, (gZ x : ℚ) = (D : ℚ) * g x := fun x ↦ by
      have hprod : D = (g x).den * ∏ y ∈ Finset.univ.erase x, (g y).den :=
        (Finset.mul_prod_erase Finset.univ (fun y ↦ (g y).den) (Finset.mem_univ x)).symm
      rw [hprod]
      dsimp only [gZ]
      push_cast
      calc
        ((g x).num : ℚ) * ∏ y ∈ Finset.univ.erase x, ((g y).den : ℚ)
          = (((g x).den : ℚ) * g x) * ∏ y ∈ Finset.univ.erase x, ((g y).den : ℚ) := by
            rw [mul_comm ((g x).den : ℚ), Rat.mul_den_eq_num]
        _ = (((g x).den : ℚ) * ∏ y ∈ Finset.univ.erase x, ((g y).den : ℚ)) * g x := by ring
    let c : Fin r → ℤ := fun a ↦ gZ (Sum.inl a)
    let μ : Fin n → ℤ := fun i ↦ if hi : i ∈ Q then gZ (Sum.inr ⟨i, hi⟩) else 0
    have hsumZ : (∑ a : Fin r, c a • (M a).dimVec) + μ = 0 := by
      funext i
      have hiQ := congr_fun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hiQ
      have hmul : (D : ℚ) * (∑ x : Fin r ⊕ Q, g x * v x i) = 0 := by
        rw [hiQ, mul_zero]
      rw [Finset.mul_sum, Fintype.sum_sum_type] at hmul
      have h1 : ∀ a : Fin r, (D : ℚ) * (g (Sum.inl a) * v (Sum.inl a) i) =
          ((c a * (M a).dimVec i : ℤ) : ℚ) := fun a ↦ by
        rw [← mul_assoc, ← hgZ (Sum.inl a)]
        simp [v, c]
      have h2 : ∑ q : Q, (D : ℚ) * (g (Sum.inr q) * v (Sum.inr q) i) = (μ i : ℚ) := by
        by_cases hi : i ∈ Q
        · rw [Finset.sum_eq_single (⟨i, hi⟩ : Q)]
          · rw [← mul_assoc, ← hgZ (Sum.inr ⟨i, hi⟩)]
            simp [v, μ, hi]
          · intro q _ hq
            have hne : i ≠ q.1 := fun heq ↦ hq (Subtype.ext heq.symm)
            simp [v, Pi.single_eq_of_ne hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hzero : ∀ q : Q, v (Sum.inr q) i = 0 := fun q ↦ by
            have hne : i ≠ q.1 := fun heq ↦ hi (heq ▸ q.2)
            simp [v, Pi.single_eq_of_ne hne]
          simp [hzero, μ, hi]
      simp_rw [h1] at hmul
      rw [h2] at hmul
      have hcast : (((∑ a : Fin r, c a * (M a).dimVec i) + μ i : ℤ) : ℚ) = 0 := by
        push_cast at hmul ⊢; exact hmul
      have hint := Int.cast_eq_zero (α := ℚ).mp hcast
      simpa [Finset.sum_apply] using hint
    rcases rigid_dimVec_linearIndep M hInd hPair hExt Q hQ c μ (fun q hq ↦ by simp [μ, hq])
      hsumZ with ⟨hc0, hμ0⟩
    intro x
    have hgZ0 : gZ x = 0 := by
      cases x with
      | inl a => exact congr_fun hc0 a
      | inr q =>
        have hq := congr_fun hμ0 q.1
        simpa [μ, q.2] using hq
    have hmul0 : (D : ℚ) * g x = 0 := by
      rw [← hgZ x, hgZ0, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hDpos)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Module.finrank_pi_fintype] at hle
  simpa using hle

end RigidBound

end SpeciesRep

end TauCeti
