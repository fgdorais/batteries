/-
 Copyright (c) 2026 François G. Dorais. All rights reserved.
 Released under Apache 2.0 license as described in the file LICENSE.
 Authors: François G. Dorais
-/
module

/-!
# Conversions between `Float32` and `Float`

Core's `Float32.toFloat` and `Float.toFloat32` now have a logical model, so the bit-level
conversions that used to be here are deprecated aliases for them.
-/

@[deprecated Float32.toFloat (since := "2026-12-17"), expose]
public def Float32.toFloatExact (x : Float32) : Float := x.toFloat

@[deprecated Float.toFloat32 (since := "2026-12-17"), expose]
public def Float.toFloat32RN (x : Float) : Float32 := x.toFloat32
