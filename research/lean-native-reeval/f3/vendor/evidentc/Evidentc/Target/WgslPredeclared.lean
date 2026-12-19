import Evidentc.StringEq

/-!
# The predeclared identifiers of WGSL

WGSL predeclares types, type-generators, type aliases, enumerants and built-in functions
(§ 5 Declaration and Scope: "Certain objects are provided by the WebGPU implementation, and
are treated as if they have been declared before the start of the WGSL module source"). A
declaration in a function, a formal parameter included, may have the name of a predeclared
object; within its scope the name then denotes the declaration, not the predeclared object
(§ 5: an identifier resolves to the nearest non-module-scope declaration first, to a
predeclared object last). A printed function that names a predeclared object after such a
declaration then means something else: naga 30.0.2 rejects
`fn f(array: u32) -> array<u32, 1> { return array<u32, 1>(array); }` ("local declaration
cannot be called"), and the same function with a parameter named `u32` ("unexpected
expression").

`predeclared` lists the names, so that a lowering can refuse them as names of parameters and
declarations. The list is taken from the WGSL Editor's Draft (the source `wgsl/index.bs` of
<https://github.com/gpuweb/gpuweb>, read on 2026-12-01; the section numbers below are those of
that draft, which agree with the Candidate Recommendation Draft of 28 November 2026 cited in
`Evidentc.Wgsl` for § 5 and § 6.2.9):

* the types and type-generators of § 6.10 Predeclared Types and Type-Generators Summary;
* the type aliases of § 6.2.6 Vector Types and § 6.2.7 Matrix Types;
* the enumerants of § 6.4.1 Predeclared enumerants;
* the built-in functions of § 17 Built-in Functions, named in its section headings, which
  include the value constructors (`array`, `u32`, `vec2`, ...).

A name that a later version adds is not in the list; one that it removes is still rejected,
which is only stricter. Keywords and reserved words (§ 3.6 Keywords, § 3.7 Identifiers,
§ 16 Keyword and Token Summary) are not predeclared names: they cannot be identifiers at all,
and are not listed. Whether a name is a WGSL identifier at all (not a keyword or reserved word,
and of the form of § 3.7) is a separate rule, `Evidentc.Target.isIdentifier` in
`Evidentc.Target.Identifier`, which the checks apply together with this list
(`Evidentc.Target.validName`).

## The checks reject the whole list

Every check of the IR that names are printed by (`Ir.Program.checked`, `Ir.F32Program.checked`,
`Ir.ArrayProgram.checked` and `inPlaceChecked`, `Ir.IndexedProgram.checked` and
`stateChecked`, `Ir.F32IndexedProgram.checked`) rejects a parameter, declaration, loop counter
or array name in `predeclared`, not only the names whose shadowing breaks the printed code.

Shadowing alone is valid WGSL. § 5 allows a declaration with the name of a predeclared object
("a user-specified declaration at module-scope or inside a function can have the same name as
a predeclared object"); a formal parameter is in scope in the function body only (§ 5,
§ 11.1 Declaring a User-defined Function), so the types of the function header still denote
the predeclared types; and the scope of a `let` or `var` begins after the end of its
declaration (§ 5, § 7 Variable and Value Declarations), so its own type does too. What breaks
is a use: a name in the body, after the declaration, that the printer means as the predeclared
object. The printers name four predeclared objects in a body: `u32` and `array` (in
`array<u32, N>(...)`), `f32` (in `f32(...)`) and `select`; `ptr` and `function` appear only in
function headers.

`scripts/wgsl-predeclared-naga.py` tests this with naga 30.0.2 (result in
`scripts/wgsl-predeclared-naga.txt`): it puts each of the 268 names in 14 small shaders in the
printed forms. naga accepted every name as a `u32` parameter, a `var`, a `let` with type `f32`,
a loop counter, a loaded `let`, and a pointer parameter (also before a second pointer
parameter whose type names `ptr` and `function`). After the declaration, a `select(...)`
rejected exactly `select`, an `f32(...)` exactly `f32`, and an `array<u32, 1>(...)` exactly
`u32` and `array`. This is a test of one implementation on 14 forms, not a proof.

A narrow rule, rejecting only those four names, would hold only while the printers emit no
other predeclared name in a body. Nothing proves that: the semantics of the WGSL AST resolves
names without the predeclared objects and gives a shadowing program a value, so the lowering
theorems say nothing about the printed text here, and a template that adds, say, `min` or
`bitcast` would make the narrow rule accept a program whose printed code is invalid. Header
scoping is also tested on naga only. The whole list needs neither assumption; it rejects some
programs that print to valid WGSL (a parameter `u32` of a `Program`, or `min` anywhere), which
a model avoids by renaming, and it applies to the Rust lowerings as well, since one check
serves both targets.

This module depends on Lean core only.
-/

namespace Evidentc.Wgsl

/-- The predeclared identifiers of WGSL (see the module documentation for the source). -/
def predeclared : List String := [
    -- Types (§ 6.10)
    "bool", "f16", "f32", "i32", "sampler", "sampler_comparison", "texture_depth_2d",
    "texture_depth_2d_array", "texture_depth_cube", "texture_depth_cube_array",
    "texture_depth_multisampled_2d", "texture_external", "u32",
    -- Type-generators (§ 6.10)
    "array", "atomic", "mat2x2", "mat2x3", "mat2x4", "mat3x2", "mat3x3", "mat3x4", "mat4x2",
    "mat4x3", "mat4x4", "ptr", "texture_1d", "texture_2d", "texture_2d_array", "texture_3d",
    "texture_cube", "texture_cube_array", "texture_multisampled_2d", "texture_storage_1d",
    "texture_storage_2d", "texture_storage_2d_array", "texture_storage_3d", "vec2", "vec3", "vec4",
    -- Type aliases of vectors and matrices (§ 6.2.6, § 6.2.7)
    "vec2i", "vec3i", "vec4i", "vec2u", "vec3u", "vec4u", "vec2f", "vec3f", "vec4f", "vec2h",
    "vec3h", "vec4h", "mat2x2f", "mat2x3f", "mat2x4f", "mat3x2f", "mat3x3f", "mat3x4f", "mat4x2f",
    "mat4x3f", "mat4x4f", "mat2x2h", "mat2x3h", "mat2x4h", "mat3x2h", "mat3x3h", "mat3x4h",
    "mat4x2h", "mat4x3h", "mat4x4h",
    -- Enumerants (§ 6.4.1)
    "read", "write", "read_write", "function", "private", "workgroup", "uniform", "storage",
    "rgba8unorm", "rgba8snorm", "rgba8uint", "rgba8sint", "rgba16unorm", "rgba16snorm",
    "rgba16uint", "rgba16sint", "rgba16float", "rg8unorm", "rg8snorm", "rg8uint", "rg8sint",
    "rg16unorm", "rg16snorm", "rg16uint", "rg16sint", "rg16float", "r32uint", "r32sint", "r32float",
    "rg32uint", "rg32sint", "rg32float", "rgba32uint", "rgba32sint", "rgba32float", "bgra8unorm",
    "r8unorm", "r8snorm", "r8uint", "r8sint", "r16unorm", "r16snorm", "r16uint", "r16sint",
    "r16float", "rgb10a2unorm", "rgb10a2uint", "rg11b10ufloat",
    -- Built-in functions other than the value constructors above (§ 17)
    "bitcast", "all", "any", "select", "arrayLength", "abs", "acos", "acosh", "asin", "asinh",
    "atan", "atanh", "atan2", "ceil", "clamp", "cos", "cosh", "countLeadingZeros", "countOneBits",
    "countTrailingZeros", "cross", "degrees", "determinant", "distance", "dot", "dot4U8Packed",
    "dot4I8Packed", "exp", "exp2", "extractBits", "faceForward", "firstLeadingBit",
    "firstTrailingBit", "floor", "fma", "fract", "frexp", "insertBits", "inverseSqrt", "ldexp",
    "length", "log", "log2", "max", "min", "mix", "modf", "normalize", "pow", "quantizeToF16",
    "radians", "reflect", "refract", "reverseBits", "round", "saturate", "sign", "sin", "sinh",
    "smoothstep", "sqrt", "step", "tan", "tanh", "transpose", "trunc", "dpdx", "dpdxCoarse",
    "dpdxFine", "dpdy", "dpdyCoarse", "dpdyFine", "fwidth", "fwidthCoarse", "fwidthFine",
    "textureDimensions", "textureGather", "textureGatherCompare", "textureLoad", "textureNumLayers",
    "textureNumLevels", "textureNumSamples", "textureSample", "textureSampleBias",
    "textureSampleCompare", "textureSampleCompareLevel", "textureSampleGrad", "textureSampleLevel",
    "textureSampleBaseClampToEdge", "textureStore", "atomicLoad", "atomicStore", "atomicAdd",
    "atomicSub", "atomicMax", "atomicMin", "atomicAnd", "atomicOr", "atomicXor", "atomicExchange",
    "atomicCompareExchangeWeak", "atomicStoreMin", "atomicStoreMax", "pack4x8snorm", "pack4x8unorm",
    "pack4xI8", "pack4xU8", "pack4xI8Clamp", "pack4xU8Clamp", "pack2x16snorm", "pack2x16unorm",
    "pack2x16float", "unpack4x8snorm", "unpack4x8unorm", "unpack4xI8", "unpack4xU8",
    "unpack2x16snorm", "unpack2x16unorm", "unpack2x16float", "storageBarrier", "textureBarrier",
    "workgroupBarrier", "workgroupUniformLoad", "subgroupAdd", "subgroupExclusiveAdd",
    "subgroupInclusiveAdd", "subgroupAll", "subgroupAnd", "subgroupAny", "subgroupBallot",
    "subgroupBroadcast", "subgroupBroadcastFirst", "subgroupElect", "subgroupMax", "subgroupMin",
    "subgroupMul", "subgroupExclusiveMul", "subgroupInclusiveMul", "subgroupOr", "subgroupShuffle",
    "subgroupShuffleDown", "subgroupShuffleUp", "subgroupShuffleXor", "subgroupXor",
    "quadBroadcast", "quadSwapDiagonal", "quadSwapX", "quadSwapY", "bufferView", "bufferArrayView",
    "bufferLength"
  ]

#guard predeclared.length = 268
#guard predeclared.Nodup
#guard ["array", "ptr", "u32", "f32", "function", "select", "min"].all predeclared.contains
#guard !predeclared.contains "state"

end Evidentc.Wgsl
