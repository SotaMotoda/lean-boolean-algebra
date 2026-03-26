import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Hom.Lattice
import Mathlib.Order.Hom.BoundedLattice

--証明には無関係（長い行の改行を促す警告）
set_option linter.style.longLine false

inductive Two where
  | ff : Two
  | tt : Two
deriving DecidableEq

instance : Fintype Two where
  elems := {Two.ff, Two.tt}
  complete := fun x => by cases x <;> simp

open Two

instance : LE Two where
  le := fun x y =>
    match x, y with
    | tt, ff => False
    | _, _ => True

instance : Preorder Two where
  le_refl := fun x => match x with
    | ff => trivial
    | tt => trivial
  le_trans := fun x y z => fun hxy hyz => match x with
    | ff => trivial
    | tt => match y with
      | ff => False.elim hxy
      | tt => match z with
        | ff => False.elim hyz
        | tt => trivial

instance : PartialOrder Two where
  le_antisymm := fun x y => fun hxy hyx => match x, y with
    | ff, ff => rfl
    | ff, tt => False.elim hyx
    | tt, ff => False.elim hxy
    | tt, tt => rfl

instance : SemilatticeSup Two where
  sup := fun x y => match x,y with
    | ff, ff => ff
    | _, _ => tt
  le_sup_left := fun x y => match x, y with
    | ff, ff => trivial
    | ff, tt => trivial
    | tt, ff => trivial
    | tt, tt => trivial
  le_sup_right := fun x y => match x, y with
    | ff, ff => trivial
    | ff, tt => trivial
    | tt, ff => trivial
    | tt, tt => trivial
  sup_le := fun x y z => fun hxz hyz => match x, y, z with
    | ff, ff, ff => trivial
    | ff, ff, tt => trivial
    | ff, tt, ff => False.elim hyz
    | ff, tt, tt => trivial
    | tt, ff, ff => False.elim hxz
    | tt, ff, tt => trivial
    | tt, tt, ff => False.elim hxz
    | tt, tt, tt => trivial

instance : SemilatticeInf Two where
  inf := fun x y => match x, y with
    | tt, tt => tt
    | _, _ => ff
  inf_le_left := fun x y => match x, y with
    | ff, ff => trivial
    | ff, tt => trivial
    | tt, ff => trivial
    | tt, tt => trivial
  inf_le_right := fun x y => match x, y with
    | ff, ff => trivial
    | ff, tt => trivial
    | tt, ff => trivial
    | tt, tt => trivial
  le_inf := fun x y z => fun hxy hxz => match x, y, z with
    | ff, ff, ff => trivial
    | ff, ff, tt => trivial
    | ff, tt, ff => trivial
    | ff, tt, tt => trivial
    | tt, ff, ff => False.elim hxy
    | tt, ff, tt => False.elim hxy
    | tt, tt, ff => False.elim hxz
    | tt, tt, tt => trivial

instance : Lattice Two where

instance : DistribLattice Two where
  le_sup_inf := fun x y z => match x, y, z with
    | ff, ff, ff => trivial
    | ff, ff, tt => trivial
    | ff, tt, ff => trivial
    | ff, tt, tt => trivial
    | tt, ff, ff => trivial
    | tt, ff, tt => trivial
    | tt, tt, ff => trivial
    | tt, tt, tt => trivial

instance : HasCompl Two where
  compl := fun x => match x with
    | ff => tt
    | tt => ff

instance : SDiff Two where
  sdiff := fun x y => match x, y with
    | ff, ff => ff
    | ff, tt => ff
    | tt, ff => tt
    | tt, tt => ff

instance : HImp Two where
  himp := fun x y => match x, y with
    | ff, ff => tt
    | ff, tt => tt
    | tt, ff => ff
    | tt, tt => tt

instance : Top Two where
  top := tt

instance : Bot Two where
  bot := ff

instance : BooleanAlgebra Two where
  inf_compl_le_bot := fun x => match x with
    | ff => trivial
    | tt => trivial
  top_le_sup_compl := fun x => match x with
    | ff => trivial
    | tt => trivial
  le_top := fun x => match x with
    | ff => trivial
    | tt => trivial
  bot_le := fun x => match x with
    | ff => trivial
    | tt => trivial
  sdiff_eq := fun x y => match x, y with
    | ff, ff => rfl
    | ff, tt => rfl
    | tt, ff => rfl
    | tt, tt => rfl
  himp_eq := fun x y => match x, y with
    | ff, ff => rfl
    | ff, tt => rfl
    | tt, ff => rfl
    | tt, tt => rfl

def DAlgebra (A : Type*) := (A -> Two) -> Two

instance {A : Type*} : LE (DAlgebra A) where
  le := fun x y => ∀ v, (x v) <= (y v)

instance {A : Type*} : Preorder (DAlgebra A) where
  le_refl := fun x => fun v => le_refl (x v)

  le_trans := fun x y z => fun hxy hyz => fun v => le_trans (hxy v) (hyz v)

instance {A : Type*} : PartialOrder (DAlgebra A) where
  le_antisymm := fun _ _ => fun hxy hyx => funext fun v => le_antisymm (hxy v) (hyx v)

instance {A : Type*} : SemilatticeSup (DAlgebra A) where
  sup x y := fun v => SemilatticeSup.sup (x v) (y v)
  le_sup_left := fun _ _ => fun _ => le_sup_left
  le_sup_right := fun _ _ => fun _ => le_sup_right

  sup_le := fun _ _ _ => fun hxz hyz => fun v => sup_le (hxz v) (hyz v)

instance {A : Type*} : SemilatticeInf (DAlgebra A) where

  inf x y := fun v => SemilatticeInf.inf (x v) (y v)

  inf_le_left := fun _ _ => fun _ => inf_le_left

  inf_le_right := fun _ _ => fun _ => inf_le_right

  le_inf := fun _ _ _ => fun hxy hxz => fun v => le_inf (hxy v) (hxz v)

instance {A : Type*} : Lattice (DAlgebra A) where

instance {A : Type*} : DistribLattice (DAlgebra A) where
  le_sup_inf := fun _ _ _ => fun _ => le_sup_inf

instance {A : Type*} : HasCompl (DAlgebra A) where
  compl x := fun v => compl (x v)

instance {A : Type*} : SDiff (DAlgebra A) where
  sdiff x y := fun v => sdiff (x v) (y v)

instance {A : Type*} : HImp (DAlgebra A) where
  himp x y := fun v => himp (x v) (y v)

instance {A : Type*} : Top (DAlgebra A) where
  top := fun _ => tt

instance {A : Type*} : Bot (DAlgebra A) where
  bot := fun _ => ff

instance DAlgebra_is_BooleanAlgebra {A : Type*} : BooleanAlgebra (DAlgebra A) where
  inf_compl_le_bot := fun x => fun v => BooleanAlgebra.inf_compl_le_bot (x v)

  top_le_sup_compl := fun x => fun v => BooleanAlgebra.top_le_sup_compl (x v)

  le_top := fun _ => fun _ => le_top

  bot_le := fun _ => fun _ => bot_le

  sdiff_eq := fun _ _ => funext fun _ => sdiff_eq

  himp_eq := fun _ _ => funext fun _ => himp_eq

class FreeBooleanAlgebra (A : Type) (α : Type*) extends BooleanAlgebra α where
  i : A -> α
  UMP_on_i : ∀ (B : Type) [BooleanAlgebra B], ∀ (f : A → B), ∃! hom : BoundedLatticeHom α B, hom ∘ i = f

def η {A : Type} : A -> (DAlgebra A) := fun a => (fun v => v a)

variable {A : Type} [Fintype A] [DecidableEq A] {B : Type} [BooleanAlgebra B] {f : A -> B}

-- minterm v f = (⊓ {f a| v a = tt を満たす a ∈ A}) ⊓ (⊓ {(f a)ᶜ| v a = ff を満たす a ∈ A})
def minterm (v : A -> Two) (f : A -> B):=
  Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => f a) ⊓ Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (f a)ᶜ)

def lift (f : A -> B) : DAlgebra A → B :=
  fun s => Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => minterm v f)

section lemmas

-- v a = tt -> minterm v f ≤ f a
omit [DecidableEq A] in
lemma minterm_le_of_eq_tt (v : A → Two) (a : A) (hva : v a = tt) : minterm v f ≤ f a := by
  have ha_mem : a ∈ Finset.univ.filter (fun a' : A => v a' = tt) := by
    simp [Finset.mem_filter, Finset.mem_univ, hva]
  have h_inf_le : (Finset.inf (Finset.univ.filter (fun a' : A => v a' = tt)) (fun a' => f a')) ≤ f a := Finset.inf_le ha_mem
  exact le_trans inf_le_left h_inf_le

-- v a = ff -> minterm v f ≤ (f a)ᶜ
omit [DecidableEq A] in
lemma minterm_le_compl_of_eq_ff (v : A → Two) (a : A) (hva : v a = ff) : minterm v f ≤ (f a)ᶜ := by
  have ha_mem : a ∈ Finset.univ.filter (fun a' : A => v a' = ff) := by
    simp [Finset.mem_filter, Finset.mem_univ, hva]
  have h_inf_le : (Finset.inf (Finset.univ.filter (fun a' : A => v a' = ff)) (fun a' => (f a')ᶜ)) ≤ (f a)ᶜ := Finset.inf_le ha_mem
  exact le_trans inf_le_right h_inf_le

-- m_sub v S f = (⊓ {f a| v a = tt を満たす a ∈ S}) ⊓ (⊓ {(f a)ᶜ| v a = ff を満たす a ∈ S})
def m_sub (S : Finset A) (v : A → Two) (f : A → B) : B :=
  (Finset.inf (S.filter (fun a => v a = tt)) (fun a => f a)) ⊓ (Finset.inf (S.filter (fun a => v a = ff)) (fun a => (f a)ᶜ))

omit [Fintype A] in
lemma m_sub_congr_of_not_mem_tt (f : A → B) {S : Finset A} {x : A} (hx : x ∉ S) (v : A → Two) :
    m_sub S (fun a => if a = x then tt else v a) f = m_sub S v f := by
  have h_tt : S.filter (fun a => (if a = x then tt else v a) = tt) = S.filter (fun a => v a = tt) := by
    ext a
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · simp [hax]
  have h_ff : S.filter (fun a => (if a = x then tt else v a) = ff) = S.filter (fun a => v a = ff) := by
    ext a
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · simp [hax]
  dsimp [m_sub]
  rw [h_tt, h_ff]

omit [Fintype A] in
lemma m_sub_congr_of_not_mem_ff (f : A → B) {S : Finset A} {x : A} (hx : x ∉ S) (v : A → Two) :
    m_sub S (fun a => if a = x then ff else v a) f = m_sub S v f := by
  have h_tt : S.filter (fun a => (if a = x then ff else v a) = tt) = S.filter (fun a => v a = tt) := by
    ext a
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · simp [hax]
  have h_ff : S.filter (fun a => (if a = x then ff else v a) = ff) = S.filter (fun a => v a = ff) := by
    ext a
    by_cases hax : a = x
    · subst hax
      simp [hx]
    · simp [hax]
  dsimp [m_sub]
  rw [h_tt, h_ff]

-- 任意の有限集合 S で、 ⊔ {m_sub f S v | v ∈ A -> Two} = ⊤
theorem sup_univ_m_sub_eq_top (f : A → B) (S : Finset A) : Finset.sup (Finset.univ : Finset (A → Two)) (fun v => m_sub S v f) = ⊤ := by
  --数学的帰納法を用いる
  induction S using Finset.induction_on with
  | empty =>
      apply le_antisymm le_top
      let v0 : A → Two := fun _ => ff
      have hv0 : v0 ∈ (Finset.univ : Finset (A → Two)) := Finset.mem_univ v0
      have : ⊤ ≤ Finset.sup (Finset.univ : Finset (A → Two)) (fun v => m_sub ∅ v f) := by
        simpa [m_sub] using (Finset.le_sup (f := fun v => m_sub ∅ v f) hv0)
      exact this
  | @insert x s hx IH =>
      -- v x の値で univ を 2 分割
      let P : (A → Two) → Prop := fun v => v x = tt
      have h_filter_union : (Finset.univ.filter P ∪ Finset.univ.filter (fun v => v x = ff)) = (Finset.univ : Finset (A → Two)) := by
        ext v
        simp [P, Finset.mem_union, Finset.mem_filter]
        cases (v x) <;> simp
      have h_split : Finset.sup (Finset.univ : Finset (A → Two)) (fun v => m_sub (insert x s) v f) =
            Finset.sup (Finset.univ.filter P) (fun v => m_sub (insert x s) v f) ⊔ Finset.sup (Finset.univ.filter (fun v => v x = ff)) (fun v => m_sub (insert x s) v f) := by
        calc
          Finset.sup (Finset.univ : Finset (A → Two)) (fun v => m_sub (insert x s) v f)
              = Finset.sup ((Finset.univ.filter P ∪ Finset.univ.filter (fun v => v x = ff)) : Finset (A → Two))
                  (fun v => m_sub (insert x s) v f) := by
                    simp [h_filter_union]
          _ = _ := by simp [Finset.sup_union]
      rw [h_split]
      have h_left : Finset.sup (Finset.univ.filter P) (fun v => m_sub (insert x s) v f) = Finset.sup (Finset.univ.filter P) (fun v => m_sub s v f ⊓ f x) := by
        refine Finset.sup_congr rfl ?_
        intro v hv
        have hvx : v x = tt := (Finset.mem_filter.1 hv).2
        simp [m_sub, hvx, Finset.filter_insert, Finset.inf_insert, inf_assoc, inf_comm]
      have h_right : Finset.sup (Finset.univ.filter (fun v => v x = ff)) (fun v => m_sub (insert x s) v f) = Finset.sup (Finset.univ.filter (fun v => v x = ff)) (fun v => m_sub s v f ⊓ (f x)ᶜ) := by
        refine Finset.sup_congr rfl ?_
        intro v hv
        have hvx : v x = ff := (Finset.mem_filter.1 hv).2
        simp [m_sub, hvx, Finset.filter_insert, Finset.inf_insert, inf_left_comm, inf_comm]
      rw [h_left, h_right]
      have sup_filter_tt_eq : Finset.sup (Finset.univ.filter P) (fun v => m_sub s v f ⊓ f x) = Finset.sup (Finset.univ : Finset (A → Two)) (fun v => m_sub s v f ⊓ f x) := by
        apply le_antisymm
        · refine Finset.sup_le ?_
          intro v hv
          exact Finset.le_sup (f := fun v => m_sub s v f ⊓ f x)
            (Finset.mem_univ v)
        · refine Finset.sup_le ?_
          intro v hv
          let v' : A → Two := fun a => if a = x then tt else v a
          have hv' : v' ∈ Finset.univ.filter P := by
            simp [P, v']
          have hm : m_sub s v' f = m_sub s v f := m_sub_congr_of_not_mem_tt f hx v
          have : m_sub s v f ⊓ f x = m_sub s v' f ⊓ f x := by simp [hm]
          exact this.trans_le (Finset.le_sup (f := fun v => m_sub s v f ⊓ f x) hv')

      have sup_filter_ff_eq : Finset.sup (Finset.univ.filter (fun v => v x = ff)) (fun v => m_sub s v f ⊓ (f x)ᶜ) = Finset.sup (Finset.univ : Finset (A → Two)) (fun v => m_sub s v f ⊓ (f x)ᶜ) := by
        apply le_antisymm
        · refine Finset.sup_le ?_
          intro v hv
          exact Finset.le_sup (f := fun v => m_sub s v f ⊓ (f x)ᶜ) (Finset.mem_univ v)
        · refine Finset.sup_le ?_
          intro v hv
          let v' : A → Two := fun a => if a = x then ff else v a
          have hv' : v' ∈ Finset.univ.filter (fun v => v x = ff) := by simp [v']
          have hm : m_sub s v' f = m_sub s v f := m_sub_congr_of_not_mem_ff f hx v
          have : m_sub s v f ⊓ (f x)ᶜ = m_sub s v' f ⊓ (f x)ᶜ := by simp [hm]
          exact this.trans_le
            (Finset.le_sup (f := fun v => m_sub s v f ⊓ (f x)ᶜ) hv')

      rw [sup_filter_tt_eq, sup_filter_ff_eq]
      rw [← Finset.sup_inf_distrib_right, ← Finset.sup_inf_distrib_right, IH]
      simp

-- ⊔ {minterm v f | v ∈ A -> Two} = ⊤
theorem sup_univ_minterm_eq_top (B : Type) [BooleanAlgebra B] (f : A → B) : Finset.sup (Finset.univ : Finset (A → Two)) (fun v => minterm v f) = (⊤ : B) := by
  -- S = univ を適用し、m_sub univ = minterm
  have h_eq : (fun v => minterm v f) = (fun v => m_sub (Finset.univ : Finset A) v f) := by
    funext v
    simp [minterm, m_sub]
  simpa [h_eq] using (sup_univ_m_sub_eq_top f (Finset.univ : Finset A))

end lemmas

section homStructure

theorem map_sup : ∀ (s t : DAlgebra A), lift f (s ⊔ t) = (lift f) s ⊔ (lift f) t := by
  intro s t
  unfold lift
  -- filter の和集合分解
  have h_filter_union : Finset.univ.filter (fun v => (s ⊔ t) v = tt) = (Finset.univ.filter (fun v => s v = tt) ∪ Finset.univ.filter (fun v => t v = tt)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    have : (s ⊔ t) v = s v ⊔ t v := rfl
    rw [this]
    cases s v <;> cases t v <;> simp [LE.le]
  rw [h_filter_union]
  rw [Finset.sup_union]

-- v ≠ w -> minterm v f ⊓ minterm w f = ⊥
omit [DecidableEq A] in lemma
minterm_inf_eq_bot_of_ne {v w : A → Two} (hvw : v ≠ w) : minterm v f ⊓ minterm w f = (⊥ : B) := by
  -- v ≠ w なら、ある a0 で値が異なることを示し、その証明をha0とする。
  obtain ⟨a0, ha0⟩ : ∃ a0 : A, v a0 ≠ w a0 := by
    by_contra h
    apply hvw
    funext a
    by_contra hne
    exact h ⟨a, hne⟩
  -- (v a0, w a0) について場合分けし、いずれの場合も minterm v ⊓ minterm w = ⊥ を示す。
  cases hv : v a0 <;> cases hw : w a0
  · -- (ff, ff)
    exfalso; exact ha0 (by simp only [hv, hw])
  · -- (ff, tt)
    have hv_le : minterm v f ≤ (f a0)ᶜ := minterm_le_compl_of_eq_ff v a0 hv
    have hw_le : minterm w f ≤ f a0 := minterm_le_of_eq_tt w a0 hw
    have hle : minterm v f ⊓ minterm w f ≤ (f a0)ᶜ ⊓ f a0 := inf_le_inf hv_le hw_le
    apply le_antisymm
    · simpa [inf_comm, inf_compl_eq_bot] using hle
    · exact bot_le
  · -- (tt, ff)
    have hv_le : minterm v f ≤ f a0 := minterm_le_of_eq_tt v a0 hv
    have hw_le : minterm w f ≤ (f a0)ᶜ := minterm_le_compl_of_eq_ff w a0 hw
    have hle : minterm v f ⊓ minterm w f ≤ f a0 ⊓ (f a0)ᶜ := inf_le_inf hv_le hw_le
    apply le_antisymm
    · simpa [inf_compl_eq_bot] using hle
    · exact bot_le
  · -- (tt, tt)
    exfalso; exact ha0 (by simp only [hv, hw])

theorem map_inf : ∀ (s t : DAlgebra A), lift f (s ⊓ t) = (lift f) s ⊓ (lift f) t := by
  intro s t
  unfold lift
  have h_filter : Finset.univ.filter (fun v => (s ⊓ t) v = tt) = Finset.univ.filter (fun v => s v = tt ∧ t v = tt) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : (s ⊓ t) v = s v ⊓ t v := rfl
    rw [this]
    cases s v <;> cases t v <;> simp [LE.le]
  rw [h_filter]

  let g : (A → Two) → B := fun v => minterm v f
  let S : Finset (A → Two) := Finset.univ.filter (fun v => s v = tt)
  let T : Finset (A → Two) := Finset.univ.filter (fun v => t v = tt)
  let U : Finset (A → Two) := Finset.univ.filter (fun v => s v = tt ∧ t v = tt)
  -- ゴールを sup U g = sup S g ⊓ sup T g に置き換える
  change Finset.sup U g = Finset.sup S g ⊓ Finset.sup T g

  -- 反対称律で sup U g = sup S g ⊓ sup T g を示す
  apply le_antisymm
  · -- sup U g ≤ sup S g ⊓ sup T g
    refine Finset.sup_le_iff.mpr ?_
    intro v hvU
    have hst : s v = tt ∧ t v = tt := (Finset.mem_filter.1 hvU).2
    have hvS : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, hst.1⟩
    have hvT : v ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ v, hst.2⟩
    exact le_inf (Finset.le_sup (s := S) (f := g) hvS) (Finset.le_sup (s := T) (f := g) hvT)
  · -- sup S g ⊓ sup T g ≤ sup U g
    calc
      Finset.sup S g ⊓ Finset.sup T g
        = Finset.sup S (fun v => g v ⊓ Finset.sup T g) := by
            simpa using (Finset.sup_inf_distrib_right (s := S) (f := g) (a := Finset.sup T g))
      _ = Finset.sup S (fun v => Finset.sup T (fun w => g v ⊓ g w)) := by
            refine Finset.sup_congr rfl ?_
            intro v hvS
            simpa using (Finset.sup_inf_distrib_left (s := T) (f := fun w => g w) (a := g v))
      _ ≤ Finset.sup U g := by
            refine Finset.sup_le_iff.mpr ?_
            intro v hvS
            refine Finset.sup_le_iff.mpr ?_
            intro w hwT
            by_cases hvw : v = w
            · subst hvw
              have hs_v : s v = tt := by simpa [S] using hvS
              have ht_v : t v = tt := by simpa [T] using hwT
              have hvU : v ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ v, And.intro hs_v ht_v⟩
              -- g v ⊓ g v = g v ≤ sup U g
              simpa [inf_idem] using (Finset.le_sup (s := U) (f := g) hvU)
            · have hbot : g v ⊓ g w = (⊥ : B) := by
                -- v ≠ w なら minterm が補元の組を含むので ⊥
                simpa [g] using (minterm_inf_eq_bot_of_ne hvw)
              -- ⊥ ≤ sup は自明
              simp [hbot]
#print axioms map_inf

theorem map_top : (lift f) (⊤ : DAlgebra A) = (⊤ : B) := by
  -- ⊤ は常に tt なので、すべての v がフィルター条件を満たす
  unfold lift
  have h_filter : Finset.univ.filter (fun v => (⊤ : DAlgebra A) v = tt) = (Finset.univ : Finset (A → Two)) := by
    ext v
    simp [Top.top]
  simpa [h_filter] using (sup_univ_minterm_eq_top B f)

theorem map_bot : (lift f) (⊥ : DAlgebra A) = (⊥ : B) := by
  unfold lift
  simp

def homStructure : BoundedLatticeHom (DAlgebra A) B := {
  toFun := lift f
  map_sup' := map_sup
  map_inf' := map_inf
  map_top' := map_top
  map_bot' := map_bot
}

end homStructure

section lift_comm

-- x ≤ y ↔ xᶜ ⊔ y = ⊤
lemma le_iff_compl_sup_eq_top (x y : B) : x ≤ y ↔ xᶜ ⊔ y = ⊤ := by
  constructor
  · intro hxy
    apply le_antisymm le_top
    have : ⊤ ≤ xᶜ ⊔ y := by
      have h1 : xᶜ ⊔ x ≤ xᶜ ⊔ y := sup_le_sup_left hxy _
      simpa [compl_sup_eq_top] using h1
    exact this
  · intro hsup
    -- `x ⊓ y = x` を示して `x ≤ y` に戻す
    have hx : x ⊓ y = x := by
      calc
        x ⊓ y
            = ⊥ ⊔ (x ⊓ y) := by simp
        _   = (x ⊓ xᶜ) ⊔ (x ⊓ y) := by simp
        _   = x ⊓ (xᶜ ⊔ y) := by simp [inf_sup_left]
        _   = x ⊓ ⊤ := by simp [hsup]
        _   = x := by simp
    exact inf_eq_left.mp hx

-- v a0 の値（tt/ff）で Finset.univ を分割できる
lemma univ_filter_tt_union_univ_filter_ff (a0 : A) : (Finset.univ.filter (fun v : A → Two => v a0 = tt) ∪ Finset.univ.filter (fun v : A → Two => v a0 = ff)) = (Finset.univ : Finset (A → Two)) := by
  ext v
  simp only [Finset.mem_union, Finset.mem_filter]
  cases (v a0) <;> simp

-- a0 を固定したときの「tt 側」と「ff 側」それぞれの minterm の sup
def supMintermTT (f : A → B) (a0 : A) : B := Finset.sup (Finset.univ.filter (fun v : A → Two => v a0 = tt)) (fun v => minterm v f)

def supMintermFF (f : A → B) (a0 : A) : B := Finset.sup (Finset.univ.filter (fun v : A → Two => v a0 = ff)) (fun v => minterm v f)

-- 全体の sup は「tt 側」と「ff 側」に分割できる
lemma sup_minterm_eq_supMintermTT_sup_supMintermFF (f : A → B) (a0 : A) :
    Finset.sup (Finset.univ : Finset (A → Two)) (fun v => minterm v f) = supMintermTT f a0 ⊔ supMintermFF f a0 := by
  -- 右辺をいったん展開する
  simp only [supMintermTT, supMintermFF]
  -- (sup A) ⊔ (sup B) = sup (A ∪ B)
  rw [← Finset.sup_union]
  -- sup (A ∪ B) = sup univ
  simp only [univ_filter_tt_union_univ_filter_ff a0]

-- supMintermTT f a0 ≤ f a0
lemma supMintermTT_le (f : A → B) (a0 : A) : supMintermTT f a0 ≤ f a0 := by
  apply Finset.sup_le_iff.mpr
  intro v hv
  have hvx : v a0 = tt := (Finset.mem_filter.1 hv).2
  exact minterm_le_of_eq_tt v a0 hvx

-- supMintermFF f a0 ≤ (f a0)ᶜ
lemma supMintermFF_le_compl (f : A → B) (a0 : A) : supMintermFF f a0 ≤ (f a0)ᶜ := by
  apply Finset.sup_le_iff.mpr
  intro v hv
  have hvx : v a0 = ff := (Finset.mem_filter.1 hv).2
  exact minterm_le_compl_of_eq_ff v a0 hvx

-- f a0 ≤ supMintermTT f a0
lemma le_supMintermTT (f : A → B) (a0 : A) : f a0 ≤ supMintermTT f a0 := by
  -- f a0 ≤ supMintermTT f a0 から (f a0)ᶜ ⊔ supMintermTT f a0 = ⊤ にゴールを変更する
  apply (le_iff_compl_sup_eq_top (f a0) (supMintermTT f a0)).mpr
  -- (f a0)ᶜ ⊔ supMintermTT f a0 = ⊤ から ⊤ = (f a0)ᶜ ⊔ supMintermTT f a0 にゴールを変更する
  apply le_antisymm le_top
  calc
    ⊤ = Finset.sup (Finset.univ : Finset (A → Two)) (fun v => minterm v f) := by
          exact (sup_univ_minterm_eq_top B f).symm
    _ = supMintermTT f a0 ⊔ supMintermFF f a0 := by
          simpa using (sup_minterm_eq_supMintermTT_sup_supMintermFF f a0)
    _ ≤ supMintermTT f a0 ⊔ (f a0)ᶜ := by
          exact sup_le_sup_left (supMintermFF_le_compl f a0) _
    _ = (f a0)ᶜ ⊔ supMintermTT f a0 := by
          simp only [sup_comm]

theorem lift_comm : (lift f) ∘ η = f := by
  -- 外延性で、(lift f) ∘ η a0 = f a0 にゴールを変更する。
  funext a0
  -- ゴールの左辺の合成関数を展開し、(lift f) ∘ η a0 = (lift f) (η a0) にする。
  simp only [Function.comp]
  -- 両方向の不等式に反対称律を用いて、等式を示す。
  exact le_antisymm (supMintermTT_le f a0) (le_supMintermTT f a0)

end lift_comm

section lift_unique

-- DAlgebra 側の minterm（評価 w に対して v と w が一致するときだけ tt になる）
def mintermD (v : A → Two) : DAlgebra A :=
  (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => η a)) ⊓ (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (η a)ᶜ))

def evalSupBot (w : A → Two) : SupBotHom (DAlgebra A) Two := {
  toFun := fun s => s w
  map_sup' := by intro x y; rfl
  map_bot' := rfl
}

def evalInfTop (w : A → Two) : InfTopHom (DAlgebra A) Two := {
  toFun := fun s => s w
  map_inf' := by intro x y; rfl
  map_top' := rfl
}

-- (⊔ {f i | i ∈ S}) w = ⊔ {(f i) w | i ∈ S}
omit [DecidableEq A] [Fintype A] in
lemma finset_sup_apply {ι : Type*} (S : Finset ι) (f : ι → DAlgebra A) (w : A → Two) : (S.sup (fun i => f i)) w = S.sup (fun i => (f i) w) := by
  change (evalSupBot w) (S.sup f) = S.sup ((evalSupBot w) ∘ f)
  exact map_finset_sup (evalSupBot w) S f

-- (⊓ {f i | i ∈ S}) w = ⊓ {(f i) w | i ∈ S}
omit [DecidableEq A] [Fintype A] in
lemma finset_inf_apply {ι : Type*} (S : Finset ι) (f : ι → DAlgebra A) (w : A → Two) : (S.inf (fun i => f i)) w = S.inf (fun i => (f i) w) := by
  change (evalInfTop w) (S.inf f) = S.inf ((evalInfTop w) ∘ f)
  exact map_finset_inf (evalInfTop w) S f


lemma le_eq_tt {x : Two} (h : tt <= x) : x = tt :=
  match x with
  | ff => by simp [LE.le] at h
  | tt => rfl

-- (mintermD v) w = tt ↔ v = w
omit [DecidableEq A] in lemma mintermD_eq_tt_iff (v w : A → Two) : (mintermD v) w = tt ↔ v = w := by
  constructor
  · intro h
    funext a
    cases hv : v a
    · -- v a = ff -> w a = ff
      have h0: a ∈ (Finset.univ.filter (fun a => v a = ff)) := by simp [hv]
      have h1: (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (η a)ᶜ)) <= (η a)ᶜ := Finset.inf_le h0
      have h2 : mintermD v ≤ (η a)ᶜ := by
        -- 推移律で、mintermD v <= mintermD vの右側 と minterm D vの右側 <= η a
        exact le_trans inf_le_right h1
      have h3: (mintermD v) w ≤ (w a)ᶜ := by simpa using (h2 w)
      have h4 : tt ≤ (w a)ᶜ := by simpa [h] using h3
      have h5 : (w a)ᶜ = ⊤ := le_eq_tt h4
      have hwa_ff : w a = ff := by simpa using h5
      simp [hwa_ff]
    · -- v a = tt -> w a = tt
      have h0: a ∈ (Finset.univ.filter (fun a => v a = tt)) := by simp [hv]
      have h1: (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => η a)) <= η a := Finset.inf_le h0
      have h2 : mintermD v ≤ η a := by
        -- 推移律で、mintermD v <= mintermD vの左側 と minterm D vの左側 <= η a
        exact le_trans inf_le_left h1
      have h3: (mintermD v) w ≤ w a := by simpa using (h2 w)
      have h4 : tt ≤ w a := by simpa [h] using h3
      have hwa_tt : w a = tt := le_eq_tt h4
      simp [hwa_tt]
  · intro hvw
    -- v = w を用いて、ゴールを (mintermD v) v = tt に置き換える
    subst hvw
    -- mintermDを展開して、ゴールを置き換える
    change
      (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => (η a : DAlgebra A))) v ⊓
        (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => ((η a : DAlgebra A)ᶜ))) v = tt

    -- (⊓ { η a | a ∈ A, v a = tt}) v = tt
    have h1 :
        (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => η a)) v = tt := by
      calc
        (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => η a)) v
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => (η a) v)) :=
              finset_inf_apply (Finset.univ.filter (fun a => v a = tt)) (fun a => η a) v
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun a => v a)) := rfl
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun _ => tt)) := by
              -- フィルター条件と関数適用の組が等しいことで全体の一致を示す
              refine Finset.inf_congr rfl ?_
              intro _ ha
              simpa using ha
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = tt)) (fun _ => ⊤)) := rfl
        _ = ⊤ := by simp
        _ = tt := rfl

    -- (⊓ { (η a)ᶜ | a ∈ A, v a = ff}) v = tt
    have h2 :
        (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (η a)ᶜ)) v = tt := by
      calc
        (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (η a)ᶜ)) v
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (η a)ᶜ v)) :=
              finset_inf_apply (Finset.univ.filter (fun a => v a = ff)) (fun a => ((η a)ᶜ)) v
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => (v a)ᶜ)) := rfl
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => ffᶜ)) := by
              refine Finset.inf_congr rfl ?_
              intro _ ha
              simpa using ha
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun a => tt)) := rfl
        _ = (Finset.inf (Finset.univ.filter (fun a => v a = ff)) (fun _ => ⊤)) := rfl
        _ = ⊤ := by simp
        _ = tt := rfl

    simp [h1, h2]

-- g ∘ η = f -> ∀ a : A, g (η a) = f a
omit [Fintype A] [DecidableEq A] in
lemma pointwise_of_comp_eq {g : BoundedLatticeHom (DAlgebra A) B} (hg : g ∘ η = f) : ∀ a : A, g (η a) = f a := by
  intro a
  simpa using congrArg (fun h : A → B => h a) hg

-- ∀ a : A, g (η a) = f a -> g (⊓ {η(a)|a ∈ S}) = ⊓ {f(a)|a ∈ S}
omit [Fintype A] [DecidableEq A] in
lemma map_finset_inf_i (g : BoundedLatticeHom (DAlgebra A) B) (f : A → B) (h : (∀ a : A, g (η a) = f a)) (S : Finset A) : g (S.inf (fun a => (η a : DAlgebra A))) = S.inf (fun a => f a) := by
  have h0 : g (S.inf (fun a => η a)) = S.inf (fun a => g (η a)) := by
    change (g.toInfTopHom) (S.inf (fun a => η a)) = S.inf ((g.toInfTopHom) ∘ (fun a => η a))
    exact map_finset_inf (g.toInfTopHom) S (fun a => η a)
  have h1 : (fun a => g (η a)) = (fun a => f a) := funext h
  simpa [h1] using h0

-- ∀ a : A, g (η a) = f a -> g (⊓ {(η(a))ᶜ|a ∈ S}) = ⊓ {(f(a))ᶜ|a ∈ S}
omit [Fintype A] [DecidableEq A] in
lemma map_finset_inf_compl_i (g : BoundedLatticeHom (DAlgebra A) B) (f : A → B) (h : ∀ a : A, g (η a) = f a) (S : Finset A) : g (S.inf (fun a => (η a)ᶜ)) = S.inf (fun a => (f a)ᶜ) := by
  -- g (⊓ {(η(a))ᶜ|a ∈ S}) = ⊓ {g (η a)ᶜ| a ∈ S}
  have h0 : g (S.inf (fun a => (η a)ᶜ)) = S.inf (fun a => g (η a)ᶜ) := by
    change (g.toInfTopHom) (S.inf (fun a => (η a)ᶜ)) = S.inf ((g.toInfTopHom) ∘ (fun a => (η a)ᶜ))
    exact map_finset_inf (g.toInfTopHom) S (fun a => (η a)ᶜ)
  -- g (⊓ {(η(a))ᶜ|a ∈ S}) = ⊓ {((g (η a))ᶜ| a ∈ S}
  have h1 : g (S.inf (fun a => (η a)ᶜ)) = S.inf (fun a => (g (η a))ᶜ) := by
    simpa [map_compl'] using h0
  -- (g (η a))ᶜ = (f a)ᶜ
  have hfun : (fun a => (g (η a))ᶜ) = (fun a => (f a)ᶜ) := by simp [h]
  simpa [hfun] using h1

-- g ∘ i = f -> ∀ v : A → Two, g (mintermD v) = minterm v
omit [DecidableEq A] in
lemma map_mintermD_of_comp_eq (g : BoundedLatticeHom (DAlgebra A) B) (hg : g ∘ η = f) : ∀ v : A → Two, g (mintermD v) = minterm v f := by
  intro v
  let Stt : Finset A := Finset.univ.filter (fun a => v a = tt)
  let Sff : Finset A := Finset.univ.filter (fun a => v a = ff)
  have hi : ∀ a : A, g (η a) = f a := pointwise_of_comp_eq hg
  have h0_left : g (Stt.inf (fun a => η a)) = Stt.inf (fun a => f a) := map_finset_inf_i g f hi Stt
  have h0_right : g (Sff.inf (fun a => (η a)ᶜ)) = Sff.inf (fun a => (f a)ᶜ) := map_finset_inf_compl_i g f hi Sff
  unfold mintermD minterm
  simp [Stt, Sff, h0_left, h0_right]

-- 任意の s ∈ DAlgebra A は、s = ⊔ {mintermD v | v ∈ A -> Two, s v = tt} のように、mintermDの sup（DNF）に展開できる
lemma dnf_expand (s : DAlgebra A) : s = Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => mintermD v) := by
  -- 外延性で、ゴールを s w = (⊔ {mintermD v | s v = tt を満たす v ∈ A -> Two}) w に置き換える
  funext (w : A -> Two)

  -- (⊔ {mintermD v | v ∈ A -> Two, s v = tt}) w = ⊔ {(mintermD v) w | v ∈ A -> Two, s v = tt}
  have h_eval : (Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => mintermD v)) w = Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => (mintermD v) w) := by
    simpa using (finset_sup_apply (Finset.univ.filter (fun v => s v = tt)) (fun v => mintermD v) w)

  -- ゴールを s w = ⊔ {(mintermD v) w | v ∈ A -> Two, s v = tt} に書き換える
  rw [h_eval]
  cases hs : (s w) with
  | ff => -- s w = ff -> ⊔ {(mintermD v) w | v ∈ A -> Two, s v = tt} = ff
      -- s w = ff より、w は filter に入らない
      have hw_not : w ∉ Finset.univ.filter (fun v => s v = tt) := by simp [Finset.mem_filter, hs]
      -- w は filter に入らないから、filter 全ての v で v≠w
      have h_ne : ∀ v ∈ Finset.univ.filter (fun v => s v = tt), v ≠ w := by
        intro v hv h_eq
        subst h_eq
        exact hw_not hv
      -- したがって、mintermD v w = ff、つまり⊥
      have h_bot : ∀ v ∈ Finset.univ.filter (fun v => s v = tt), (mintermD v) w = ⊥ := by
        intro v hv
        cases h_val : (mintermD v) w
        · -- (mintermD v) w = ff
          rfl
        · -- (mintermD v) w = tt
          exfalso ; exact h_ne v hv ((mintermD_eq_tt_iff v w).mp h_val)

      -- ⊥のsupは⊥である
      have h_sup : Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => (mintermD v) w) = ⊥ := by
        simpa [Finset.sup_eq_bot_iff] using h_bot

      simpa using h_sup.symm
  | tt => -- s w = tt -> ⊔ {(mintermD v) w | v ∈ A -> Two, s v = tt} = tt
      -- w が フィルター条件を満たし、その項 (minterm D w) w がtt よって sup も tt
      have hw_mem : w ∈ Finset.univ.filter (fun v => s v = tt) := by simp [Finset.mem_filter, hs]
      have hterm : (mintermD w) w = tt := by simp [(mintermD_eq_tt_iff w w).mpr]
      have : tt ≤ Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => (mintermD v) w) := by
        simpa [hterm] using (Finset.le_sup (f := fun v => (mintermD v) w) hw_mem)
      simp [le_eq_tt this]

theorem lift_unique : ∀ (g : BoundedLatticeHom (DAlgebra A) B), (g ∘ η = f) → g = homStructure (f := f) := by
  intro g hg
  -- 外延性によって示す。toFunとの一致を示すことで、homStructureとの一致を示す。
  ext s
  have hs : s = Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => mintermD v) := dnf_expand s
  calc
    g s
        = g (Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => mintermD v)) := by
            exact congrArg g hs
    _   = Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => g (mintermD v)) := by
            exact map_finset_sup (g.toSupBotHom) (Finset.univ.filter (fun v => s v = tt)) (fun v => mintermD v)
    _   = Finset.sup (Finset.univ.filter (fun v => s v = tt)) (fun v => minterm v f) := by
            simp only [map_mintermD_of_comp_eq g hg]
    _   = homStructure s := rfl

end lift_unique

theorem Finite_DAlgebra_have_UMP_on_i : ∀ (B : Type) [BooleanAlgebra B], ∀ (f : A → B), ∃! hom : BoundedLatticeHom (DAlgebra A) B, hom ∘ η = f := by
  intro _ _ _
  exact ⟨homStructure, lift_comm, lift_unique⟩
#print axioms Finite_DAlgebra_have_UMP_on_i

instance Finite_DAlgebra_is_FreeBooleanAlgebra {A : Type} [Fintype A] [DecidableEq A]:FreeBooleanAlgebra A (DAlgebra A) where
  i := η
  UMP_on_i := Finite_DAlgebra_have_UMP_on_i
